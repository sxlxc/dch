module

public import DCH.Merger.Machine.BridgeLinks

/-! A public equality uses its next field for a pointer or the null word.
This distinguishes it from a caller's coordinate payload. -/
@[expose] public section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice BridgeCode

def RefAt (h : Storage) (i : ℕ) := ∃q,read h i 1=some (name q)
def RefsKept (h k : Storage) := ∀i,RefAt h i → RefAt k i

theorem RefAt.copy {h k : Storage} {i} (r : RefAt h i) (same : read k i 1=read h i 1) : RefAt k i := by
  obtain ⟨q,ptr⟩ := r
  exact ⟨q,same.trans ptr⟩

theorem RefAt.no_scalar {h : Storage} {i} (r : RefAt h i) (x : ℝ) : read h i 1≠some (.scalar x) := by
  obtain ⟨q,ref⟩ := r
  cases q <;> simp [ref,name]

theorem links_ref {h : Storage} {ids} (links : Links h 1 ids .nil) {i} (m : i∈ids) : RefAt h i := by
  induction ids with
  | nil => cases m
  | cons v vs ih =>
    rcases List.mem_cons.mp m with rfl|sub
    · exact ⟨vs.head?,by cases vs <;> exact links.1⟩
    · exact ih links.2 sub

end DCH.Merger.Physical.PaperReplace.EqualityIndex
