module

public import DCH.Unified.Merger.PhysMergerImpl.Intervals
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerImpl
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Link
open PointerBridgeSearch
open SymbolicBridgeSearch (SymSearchChain)


open MergerBands SymbolicBridgeSearch

/-- An interval is addressed relative to its first occurrence. Offsets
are used in proofs only. The routine takes the two endpoint addresses. -/
structure Interval (h : Rows 10) where
  a : ℕ → ℕ
  A : SymSearchChain
  j : Links
  stored : PtrChainStored h a A j
  lo : ℕ
  n : ℕ
  pos : 0 < n
  bound : lo + n ≤ A.length
  internal : Internal j lo n

namespace Interval
variable {h : Rows 10} (u v : Interval h)
def addr (i : ℕ) := u.a (u.lo+i)
def first := u.a u.lo
def last := u.a (u.lo+(u.n-1))
def model := segment u.A u.lo u.n
def jump := jumps u.j u.lo

def apart : Prop := ∀ i < u.A.length, ∀ k < v.A.length, u.a i ≠ v.a k

def heap := cut (cut h u.first u.last) v.first v.last

private theorem preserved {g : Rows 10} {b : ℕ → ℕ} {B : SymSearchChain} {k : Links}
    (chain : PtrChainStored g b B k)
    (dis : ∀ i < B.length, ∀ z < v.A.length, b i ≠ v.a z) :
    PtrChainStored (cut g v.first v.last) b B k := by
  refine ⟨chain.toLayout,?_⟩
  intro i hi
  have lo := dis i hi v.lo (by have := v.pos;have := v.bound;omega)
  have last := dis i hi (v.lo+(v.n-1)) (by have := v.pos;have := v.bound;omega)
  unfold cut
  rw [get_put (get_put (chain.nodeRow i hi) _ _ _) _ _ _]
  simp only [Interval.first,Interval.last,lo,last,↓reduceIte]

theorem chains (dis : u.apart v) :
    PtrChainStored (u.heap v) u.addr u.model u.jump ∧
    PtrChainStored (u.heap v) v.addr v.model v.jump := by
  have left := segment_stored u.stored u.pos u.bound u.internal
  have right := preserved u v.stored (fun i hi k hk => (dis k hk i hi).symm)
  refine ⟨preserved v left ?_,segment_stored right v.pos v.bound v.internal⟩
  intro i hi k hk
  change i < u.n at hi
  exact dis _ (by have := u.bound;omega) k hk

def query (z : SymSep) (sep : ℕ) (start : SearchPosition) : Update.Query :=
  ⟨u.model,v.model,z,(fun side => if side then v.jump else u.jump),u.addr,v.addr,sep,start⟩
end Interval

end Link

end DCH.Unified.Merger.PhysMergerImpl
