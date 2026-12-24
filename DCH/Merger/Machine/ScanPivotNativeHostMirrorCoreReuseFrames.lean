module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreReuseStep
import Mathlib.Tactic

/-! A forward list retains both edge fingers, the old station pointer, the materialized projection and its status code. Links are installed in the same records. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

structure Preserved (h k : Storage) (base : Finset ℕ) : Prop where
  keys : k.keys=h.keys
  read : ∀i f,i∈base ∨ (f≠6 ∧ f≠8) → FingerTree.Code.read k i f=FingerTree.Code.read h i f

theorem Preserved.sample {h k base i p} (v : Preserved h k base) (s : Sample h i p) : Sample k i p := by
  obtain ⟨a,at_,x,y,d⟩ := s
  exact ⟨a,at_,(v.read _ _ (.inr (by decide))).trans x,(v.read _ _ (.inr (by decide))).trans y,
    (v.read _ _ (.inr (by decide))).trans d⟩

def Descriptor.retain {h k base tip prev a b z p} (row : Descriptor h tip prev a b z p)
    (v : Preserved h k base) : Descriptor k tip prev a b z p :=
  ⟨row.id,row.port,(v.read _ _ (.inr (by decide))).trans row.prev,
    (v.read _ _ (.inr (by decide))).trans row.low,(v.read _ _ (.inr (by decide))).trans row.high,
    (v.read _ _ (.inr (by decide))).trans row.guard,v.sample row.sample⟩

inductive Directed (h : Storage) (loc : Point→ℕ) {L : List Point} :
    Finset ℕ → Word → Word → Word → List Station → List (ColumnArray L × Point) → Word → Prop
  | done (base a b start) : Directed h loc (L:=L) base a b start [] [] .nil
  | step {base a b c d start row rest z p value xs ys} {array : ColumnArray L}
      (prev : AtRank L loc array.keys.first a b)
      (next : AtRank L loc array.keys.past c d)
      (stored : Descriptor h row start c d (.ptr z) value)
      (fresh : stored.id∉base)
      (tag : read h stored.id 8=some (status p value))
      (link : read h stored.id 6=some rest)
      (tail : Directed h loc (insert stored.id base) c d row xs ys rest) :
      Directed h loc base a b start ((z,p)::xs) ((array,value)::ys) row

theorem Directed.frame {h k loc L base a b start xs ys ptr} (d : Directed h loc (L:=L) base a b start xs ys ptr)
    {i : ℕ} (old : i∈base) (frame : ∀j f,j≠i ∨ (f≠6 ∧ f≠8) → read k j f=read h j f) (keys : k.keys=h.keys) :
    Directed k loc base a b start xs ys ptr := by
  have kept : Preserved h k ∅ := ⟨keys,fun j f m => frame j f (.inr (m.resolve_left (Finset.notMem_empty _)))⟩
  induction d with
  | done => exact .done ..
  | step l r stored fresh tag link _ ih =>
    have ne : stored.id≠i := fun e => fresh (e ▸ old)
    exact .step l r (stored.retain kept) fresh ((frame _ _ (.inl ne)).trans tag)
      ((frame _ _ (.inl ne)).trans link) (ih (Finset.mem_insert_of_mem old))

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
