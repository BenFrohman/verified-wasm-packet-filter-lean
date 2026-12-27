/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Benjamin Stanley Frohman
-/
import VerifiedWasmFilter.Safety

namespace VerifiedWasmFilter

/-- Standard 6-field packet header schema:
    [0] protocol, [1] srcPort, [2] dstPort, [3] payloadLen, [4] flags, [5] vlanId. -/
def packetSchemaFields : UInt8 := 6

-- ============================================================================
-- Policy 1: HTTPS / SSH TCP Port Allowlist
-- Spec: protocol == 6 && (dstPort == 443 || dstPort == 22)
-- ============================================================================

def httpsSshAllowSpec (protocol _srcPort dstPort _payloadLen _flags _vlanId : UInt32) : Bool :=
  (protocol == 6) && ((dstPort == 443) || (dstPort == 22))

def httpsSshAllowCode : List Instr :=
  [ .loadField 0,          -- 0: push protocol
    .pushConst 6,          -- 1: push 6 (TCP)
    .eq,                   -- 2: protocol == 6
    .loadField 2,          -- 3: push dstPort
    .pushConst 443,        -- 4: push 443 (HTTPS)
    .eq,                   -- 5: dstPort == 443
    .loadField 2,          -- 6: push dstPort
    .pushConst 22,         -- 7: push 22 (SSH)
    .eq,                   -- 8: dstPort == 22
    .bor,                  -- 9: (dstPort == 443) || (dstPort == 22)
    .band,                 -- 10: protocol == 6 && (...)
    .brIf 1,               -- 11: if true jump to 13 (retAccept), else fallthrough to 12
    .retReject,            -- 12: reject
    .retAccept             -- 13: accept
  ]

def httpsSshAllowProgram : WireProgram :=
  { numFields := packetSchemaFields, code := httpsSshAllowCode }

theorem httpsSshAllow_valid :
    validateProgram packetSchemaFields.toNat defaultMaxStack httpsSshAllowCode = true := by
  decide

theorem httpsSshAllow_wire_roundtrip :
    decodeProgram (encodeProgram httpsSshAllowProgram) = .ok httpsSshAllowProgram := by
  exact decodeProgram_encodeProgram httpsSshAllowProgram (by decide)

theorem httpsSshAllow_correct (p0 p1 p2 p3 p4 p5 : UInt32) :
    exec defaultMaxStack httpsSshAllowCode [p0, p1, p2, p3, p4, p5] =
      .ok (if httpsSshAllowSpec p0 p1 p2 p3 p4 p5 then .accept else .reject) := by
  simp [exec, execLoop, step, httpsSshAllowCode, httpsSshAllowSpec, defaultMaxStack]
  by_cases h : p0 = 6 ∧ (p2 = 443 ∨ p2 = 22) <;> simp [h]

-- ============================================================================
-- Policy 2: MTU Payload-Length Ceiling + Non-Zero Flags Guard
-- Spec: payloadLen <= 1500 && !(flags == 0)
-- ============================================================================

def mtuFlagsGuardSpec (_protocol _srcPort _dstPort payloadLen flags _vlanId : UInt32) : Bool :=
  decide (payloadLen ≤ 1500) && !(flags == 0)

def mtuFlagsGuardCode : List Instr :=
  [ .loadField 3,          -- 0: push payloadLen
    .pushConst 1500,       -- 1: push 1500 (Ethernet MTU)
    .le,                   -- 2: payloadLen <= 1500
    .loadField 4,          -- 3: push flags
    .pushConst 0,          -- 4: push 0
    .eq,                   -- 5: flags == 0
    .bnot,                 -- 6: !(flags == 0)
    .band,                 -- 7: (payloadLen <= 1500) && !(flags == 0)
    .brIf 1,               -- 8: if true jump to 10 (retAccept)
    .retReject,            -- 9: reject
    .retAccept             -- 10: accept
  ]

def mtuFlagsGuardProgram : WireProgram :=
  { numFields := packetSchemaFields, code := mtuFlagsGuardCode }

theorem mtuFlagsGuard_valid :
    validateProgram packetSchemaFields.toNat defaultMaxStack mtuFlagsGuardCode = true := by
  decide

theorem mtuFlagsGuard_wire_roundtrip :
    decodeProgram (encodeProgram mtuFlagsGuardProgram) = .ok mtuFlagsGuardProgram := by
  exact decodeProgram_encodeProgram mtuFlagsGuardProgram (by decide)

theorem mtuFlagsGuard_correct (p0 p1 p2 p3 p4 p5 : UInt32) :
    exec defaultMaxStack mtuFlagsGuardCode [p0, p1, p2, p3, p4, p5] =
      .ok (if mtuFlagsGuardSpec p0 p1 p2 p3 p4 p5 then .accept else .reject) := by
  simp [exec, execLoop, step, mtuFlagsGuardCode, mtuFlagsGuardSpec, defaultMaxStack]
  by_cases h : p3 ≤ 1500 ∧ ¬p4 = 0 <;> simp [h]

-- ============================================================================
-- Policy 3: Compound Multi-Branch VLAN + Protocol + Port + MTU Policy
-- Spec: vlanId == 100 && protocol == 6 &&
--       (dstPort == 443 || (1024 <= dstPort && dstPort < 65535)) &&
--       payloadLen <= 1400
-- ============================================================================

def compoundVlanSpec (protocol _srcPort dstPort payloadLen _flags vlanId : UInt32) : Bool :=
  (vlanId == 100) &&
  (protocol == 6) &&
  ((dstPort == 443) || (decide ((1024 : UInt32) ≤ dstPort) && decide (dstPort < (65535 : UInt32)))) &&
  decide (payloadLen ≤ 1400)

def compoundVlanCode : List Instr :=
  [ .loadField 5,          -- 0: push vlanId
    .pushConst 100,        -- 1: push 100
    .eq,                   -- 2: vlanId == 100
    .bnot,                 -- 3: vlanId != 100
    .brIf 21,              -- 4: if vlanId != 100 jump to 26 (retReject)
    .loadField 0,          -- 5: push protocol
    .pushConst 6,          -- 6: push 6 (TCP)
    .eq,                   -- 7: protocol == 6
    .bnot,                 -- 8: protocol != 6
    .brIf 16,              -- 9: if protocol != 6 jump to 26 (retReject)
    .loadField 2,          -- 10: push dstPort
    .pushConst 443,        -- 11: push 443
    .eq,                   -- 12: dstPort == 443
    .pushConst 1024,       -- 13: push 1024
    .loadField 2,          -- 14: push dstPort
    .le,                   -- 15: 1024 <= dstPort
    .loadField 2,          -- 16: push dstPort
    .pushConst 65535,      -- 17: push 65535
    .lt,                   -- 18: dstPort < 65535
    .band,                 -- 19: (1024 <= dstPort) && (dstPort < 65535)
    .bor,                  -- 20: dstPort == 443 || (1024 <= dstPort && dstPort < 65535)
    .loadField 3,          -- 21: push payloadLen
    .pushConst 1400,       -- 22: push 1400
    .le,                   -- 23: payloadLen <= 1400
    .band,                 -- 24: portOk && (payloadLen <= 1400)
    .brIf 1,               -- 25: if true jump to 27 (retAccept), else fallthrough to 26
    .retReject,            -- 26: reject
    .retAccept             -- 27: accept
  ]

def compoundVlanProgram : WireProgram :=
  { numFields := packetSchemaFields, code := compoundVlanCode }

theorem compoundVlan_valid :
    validateProgram packetSchemaFields.toNat defaultMaxStack compoundVlanCode = true := by
  decide

theorem compoundVlan_wire_roundtrip :
    decodeProgram (encodeProgram compoundVlanProgram) = .ok compoundVlanProgram := by
  exact decodeProgram_encodeProgram compoundVlanProgram (by decide)

theorem compoundVlan_correct (p0 p1 p2 p3 p4 p5 : UInt32) :
    exec defaultMaxStack compoundVlanCode [p0, p1, p2, p3, p4, p5] =
      .ok (if compoundVlanSpec p0 p1 p2 p3 p4 p5 then .accept else .reject) := by
  simp [exec, execLoop, step, compoundVlanCode, compoundVlanSpec, defaultMaxStack]
  by_cases h5 : p5 = 100 <;> simp [h5]
  by_cases h0 : p0 = 6 <;> simp [h0]
  by_cases hp : (p2 = 443 ∨ 1024 ≤ p2 ∧ p2 < 65535) ∧ p3 ≤ 1400 <;> simp [hp]

end VerifiedWasmFilter
