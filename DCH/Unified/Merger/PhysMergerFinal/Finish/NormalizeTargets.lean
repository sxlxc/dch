module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.NormalizeDrain
import Mathlib.Tactic

/-! Reachable pointer fields in a suspended tree or a local header. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
namespace Normal
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow
open TieBookWrapper (Heap Row Split)
open FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem Row
open FingerTree24SplitJoin (Rep)
open SplitterFast DisjointCoreCreate
open Splitter.Full (Side protect overlay protect_runs flip_runs)
open scoped Classical
open DisjointCoreTwoPhase (traversal)

variable {s t : Mem} {xs ys zs : List Item} {p q : ℕ} {a g b f h : Rows}
  {es : Entries} {c : ProtectedColoring es.length} {w : Word} {v : Regs}
  {back : Bool} {far credit : ℕ}
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

def Internal (h : Heap) (w : Word) := ∀ i, w = .ptr i → i ∈ h.keys

theorem root_key (open_ : OpenShape w xs p a) : Internal a w := by
  intro j eq
  subst w
  cases open_ with
  | live tree =>
    obtain ⟨_,t,e,_,_,_,keys,_⟩ := tree
    rw [keys,←e];exact List.mem_toFinset.mpr (FingerTree24SplitJoin.root_mem t)

theorem ptr_key (open_ : OpenShape w xs p a) (k : ℕ) : Internal a (ptr xs k) := by
  intro j eq
  cases k with
  | zero => contradiction
  | succ k =>
    rw [ptr_succ] at eq
    cases e : xs[k]? with
    | none => rw [e] at eq;contradiction
    | some it =>
      rw [e] at eq
      obtain rfl := Word.ptr.inj eq
      have mem : it ∈ xs := List.mem_of_getElem? e
      cases open_ with
      | empty => contradiction
      | live tree =>
        obtain ⟨_,t,_,rfl,_,_,keys,_⟩ := tree
        rw [keys,List.mem_toFinset]
        exact List.mem_append_left _ (List.mem_map_of_mem mem)

theorem open_targets (open_ : OpenShape w xs p a) : Payload.Targets a (values xs) := by
  cases open_ with
  | empty => simp [Payload.Targets]
  | live tree => exact Payload.targets tree

theorem wrapped_targets {j : Bool} (head : Header j w v a h)
    (links : Payload.LocalRow a (snap v j)) (data : Payload.Targets a es) :
    Payload.Targets h es := by
  obtain ⟨z,rfl,_,rfl⟩ := head
  intro i r lk f i' e
  have inc : i' ∈ a.keys → i' ∈ (a.insert z (snap v j)).keys := by
    rw [keys_insert_eq];exact Finset.mem_insert_of_mem
  by_cases eq : i = z
  · subst i
    rw [Finmap.lookup_insert] at lk
    obtain rfl := Option.some.inj lk
    exact .inl (inc (links f i' e))
  rw [Finmap.lookup_insert_of_ne _ eq] at lk
  exact (data _ _ lk f i' e).imp inc id

theorem node_key {x : Node} (fac : SplitterFast.Face xs a x) : Internal a x.w := by
  rintro i e
  obtain rfl := Word.ptr.inj e
  exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some fac.lk)

theorem local_search {j k r : ℕ} {l m n : Word} (spot : Location xs a j k r l m n) :
    Internal a l ∧ Internal a m ∧ Internal a n := by
  cases spot with
  | climb path =>
    obtain ⟨⟨_,_,left⟩,_,right⟩ := path.path.edges
    exact ⟨by simp [Internal,mode],node_key left.face,node_key right.face⟩
  | down seg _ _ =>
    obtain ⟨d,rfl,_,b⟩ := seg.view
    exact ⟨by simp [Internal,mode],node_key b.face,by simp [Internal]⟩

theorem stored_single (tree : Single v es c p a) (nil : v 11 = .nil) :
    Payload.LocalRow a (snap v false) ∧ Payload.Targets a es := by
  obtain ⟨xs,k,m,eq,open_,left,right,⟨l,r,live⟩,_⟩ := tree
  obtain ⟨one,two,three⟩ := local_search live.loc
  refine ⟨?_,eq ▸ open_targets open_⟩
  intro i j e
  fin_cases i
  · exact root_key open_ _ e
  · exact ptr_key open_ 1 _ ((ptr_first xs).trans (left.symm.trans e))
  · exact ptr_key open_ xs.length _ ((ptr_last xs).trans (right.symm.trans e))
  · exact one _ e
  · exact two _ e
  · exact three _ e
  · exact ptr_key open_ l _ (live.left.symm.trans e)
  · exact ptr_key open_ r _ (live.right.symm.trans e)
  · exact Word.noConfusion (nil.symm.trans e)
  exact Word.noConfusion (show Word.scalar _ = Word.ptr _ from e)

end Normal
end DCH.Unified.Merger.PhysMergerFinal.Finish
