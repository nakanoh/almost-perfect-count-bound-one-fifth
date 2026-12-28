module

public import Almost.Statistics

/-!
# The certificate as typed data

After decoding JSON, record the seven fields in schema order. The inner
names are empty for scalar and array entries and are the four actual keys
for the cases object. The order of the solution array is significant.
The mutations operate on decoded values. Python separately checks file
decoding, including duplicate JSON keys.
-/

namespace AlmostPerfectNumbers.Evidence

open scoped ArithmeticFunction.sigma

public abbrev Leaf := String × (String ⊕ ℕ)
public abbrev Payload := List (String × List Leaf)

@[expose] public def solutions : List ℕ :=
  [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048,
    4096, 8192, 16384, 32768, 65536, 131072]

@[expose] public def fields (xs : List ℕ) (counts : ℕ × ℕ × ℕ × ℕ) : Payload :=
  let (parts, moduli, classes, identities) := counts
  [("previous", [("", .inl "1/4")]),
   ("bound", [("", .inl "1/5")]),
   ("threshold", [("", .inl "3/20")]),
   ("H_power", [("", .inl "-1/2")]),
   ("limit", [("", .inr 200000)]),
   ("solutions", xs.map (fun x => ("", .inr x))),
   ("cases", [("parts", .inr parts), ("unit_classes", .inr classes),
     ("moduli", .inr moduli), ("last_prime_identities", .inr identities)])]

@[expose] public def certificate := fields solutions (334, 72, 195, 581)

@[expose] public def model :=
  fields ((List.range 18).map fun k => 2^k)
    (Audit.stats fun k i => σ 1 (Audit.value k i))

@[expose] public def change (l : Leaf) : Leaf :=
  (l.1, match l.2 with
    | .inl s => .inl (s ++ "!")
    | .inr n => .inr (n+1))

@[expose] public def edits (x : Payload) : List Payload :=
  (x.mapIdx fun i field =>
    (List.range field.2.length).map fun j =>
      x.modify i (fun row => (row.1, row.2.modify j change))).flatten

@[expose] public def deletions (x : Payload) : List Payload :=
  (List.range x.length).map fun i => x.eraseIdx i

@[expose] public def mutations (x : Payload) := edits x ++ deletions x

/-- The literal solution array is complete, and its order agrees with the power list. -/
public theorem solutions_correct :
    (∀ n : ℕ, n ∈ solutions ↔ n ≤ 200000 ∧ AlmostPerfect n) ∧
      solutions = (List.range 18).map (fun k => (2 : ℕ)^k) :=
  ⟨fun n => (ap_finite_list n).symm, rfl⟩

/-- Compare decoded fields with the arithmetically reconstructed payload. -/
public theorem certificate_correct : certificate = model := by
  rw [model, audit_statistics]
  rfl

/-- All single-leaf edits and all single-field deletions fail equality with
the model. No two of the 34 corrupted payloads coincide. -/
public theorem rejection :
    (edits certificate).length = 27 ∧ (deletions certificate).length = 7 ∧
    (mutations certificate).length = 34 ∧ (mutations certificate).Nodup ∧
    model ∉ mutations certificate := by
  rw [← certificate_correct]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end AlmostPerfectNumbers.Evidence
