module
public import DCH.Unified.Merger.DisjointCoreWindow.SurvivingIndex
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

open PerturbCmp

def projected (e : Arc) : Point × Point := (e.1.point,e.2.point)

variable {x : Data} {r : ℕ} {h g : Heap} {a : Anchors} {lo hi : Loc} {b : Bool}
  {I J : Inputs} {t : Params} {head : Word}

theorem Snapshot.covers (snap : Snapshot x t lo a.pivot hi g head)
    (graph : Graph x r h) (pad : TieBookWrapper.Padded I J) (c : Certificate t J x)
    (n : DisjointCoreFront.Neighbors x b a lo hi) :
    ∃ es, SavedTape g head es ∧ ∀ view : SpliceView, view.old = a.pivot.eval t →
      view.leftEnd = some (lo.eval t) → view.rightEnd = some (hi.eval t) →
      ∀ e ∈ savedEntries x lo a.pivot hi t J view, e ∈ (es.map cells).map projected := by
  obtain ⟨es,tape,os,_,exactSet,cmds⟩ := snap.listing
  refine ⟨es,tape,fun view old west east e mem => ?_⟩
  obtain ⟨⟨o,d⟩,pair,entry⟩ := Finset.mem_image.mp (Finset.mem_eraseNone.mp mem)
  have m : o ∈ damageOwners x lo a.pivot hi := (Finset.mem_product.mp pair).1
  obtain ⟨l,r,ls,rs⟩ := Placement.ownerEnds graph o (owners_mem m)
  obtain ⟨_,_,span⟩ := n.span
  have pivot := inAll (x:=x) (b:=b) (v:=a.pivot) (by simp [span])
  have dst : o.dst d ∈ x.all := by cases d <;> assumption
  have src : o.src d ∈ x.all := by cases d <;> assumption
  have red : redirect lo a.pivot hi o d ∈ x.all := by
    unfold redirect
    split
    · apply inAll (b:=b);split <;> simp [span]
    exact dst
  have equiv : (o.dst d).eval t = a.pivot.eval t ↔ (o.dst d).node = a.pivot.node := by
    rw [nodeInj graph dst pivot]
    exact ⟨List.inj_on_of_nodup_map (eval_simple pad c) dst pivot,congrArg _⟩
  have spec : ∃ q, (if (o.dst d).eval t = view.old then
      (if d then view.leftEnd else view.rightEnd) else some ((o.dst d).eval t)) = some q ∧
      (o.src d).eval t ≠ q ∧ ((o.src d).eval t,q) = e := by
    cases d <;> obtain ⟨q,eq,_,ne,rfl⟩ := RemoveBridges.entry_spec.mp entry <;> exact ⟨q,eq,ne,rfl⟩
  rw [old,west,east,if_congr equiv rfl rfl] at spec
  obtain ⟨q,eq,ne,rfl⟩ := spec
  have val : (redirect lo a.pivot hi o d).eval t = q := by
    unfold redirect
    split_ifs at eq ⊢ <;> exact Option.some.inj eq
  have diff : (o.src d).node ≠ (redirect lo a.pivot hi o d).node := fun h =>
    ne ((congrArg (Loc.eval t) ((nodeInj graph src red).mp h)).trans val)
  rw [cmds]
  refine List.mem_map.mpr ⟨command t lo a.pivot hi o d,List.mem_flatMap.mpr
    ⟨o,List.mem_toFinset.mp (exactSet.symm ▸ m),?_⟩,Prod.ext rfl val⟩
  have hit : command t lo a.pivot hi o d ∈ nontrivialArc (command t lo a.pivot hi o d) :=
    by simp [nontrivialArc,command,asCell,diff]
  cases d
  · exact List.mem_append_right _ hit
  exact List.mem_append_left _ hit

end DCH.Unified.Merger.DisjointCoreWindow
