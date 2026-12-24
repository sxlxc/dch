module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OuterLocation
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace OwnerPatch
open SpineCore.Init SpineCore.Init.Cross Set
open TieBookWrapper (Row)
variable {x : Data} {root : ℕ} {base g h : Heap} {tab : IncidentTable}
  {I A : Inputs} {K : Finset Point} {name : Name} {τ : Params} {c : Columns}
  {o : OwnerRec} {d high : Bool} {z y : SiteData} {us vs zs : List SiteData}

theorem joint (live : LiveGraph x root base g tab) (logic : BareLogical x I K name)
    (m : Model τ A I x c) (mo : o ∈ owners x) :
    ∃ us vs, AtJoint x tab o us vs := by
  obtain ⟨w,desc⟩ := m.describe mo
  obtain ⟨_,_,us,vs,seq,l,r⟩ := m.place w
  exact ⟨_,_,location live logic m mo desc seq (last_eq l) (first_eq r) m.shape.nonempty⟩

theorem AtJoint.mem (j : AtJoint x tab o us vs)
    (e : near high us vs = some z) : z ∈ spine x := by
  rw [j.seq]
  cases high
  · exact List.mem_append_right _ (List.mem_of_mem_head? e)
  exact List.mem_append_left _ (List.mem_of_getLast? e)

theorem AtJoint.covers (j : AtJoint x tab o us vs) (ne : spine x ≠ []) :
    ∃ high, ∃ z ∈ spine x, Cross.target tab high z = some o.addr := by
  by_contra! miss
  have a (b) : near b us vs = none := by
    cases e : near b us vs with
    | none => rfl
    | some z =>
      have m := j.mem e
      exact (miss b z m ((j.hit b z m).mpr e)).elim
  have vu := List.head?_eq_none_iff.mp (show vs.head? = none from a false)
  have uu := List.getLast?_eq_none_iff.mp (show us.getLast? = none from a true)
  exact ne (by rw [j.seq,uu,vu]; rfl)

theorem covers (live : LiveGraph x root base g tab) (logic : BareLogical x I K name)
    (m : Model τ A I x c) (mo : o ∈ owners x) :
    ∃ high, ∃ z ∈ spine x, Cross.target tab high z = some o.addr := by
  obtain ⟨_,_,j⟩ := joint live logic m mo
  exact j.covers m.shape.nonempty

theorem AtJoint.pick_eq (j : AtJoint x tab o us vs) (high : Bool) :
    pick tab high o.addr .nil (spine x) = optPtr ((near high us vs).map SiteData.addr) := by
  cases e : near high us vs with
  | none =>
    apply pick_none
    intro z n hit
    have bad := e.symm.trans ((j.hit high z n).mp hit)
    contradiction
  | some z =>
    have mz := j.mem e
    rw [pickHit .nil (.ptr z.addr) ⟨z,mz,(j.hit _ _ mz).mpr e⟩]
    suffices ∀ zs : List SiteData, zs ⊆ spine x → pick tab high o.addr (.ptr z.addr) zs = .ptr z.addr from
      this _ (List.Subset.refl _)
    intro zs
    induction zs with
    | nil => intro; rfl
    | cons u ys ih =>
      intro sub
      have step : (if Cross.target tab high u = some o.addr then Word.ptr u.addr
          else Word.ptr z.addr) = Word.ptr z.addr := by
        split
        · rename_i a
          have eq := Option.some.inj (e.symm.trans ((j.hit _ _ (sub List.mem_cons_self)).mp a))
          rw [eq]
        rfl
      rw [pick,List.foldl_cons,step]
      exact ih fun _ n => sub (.tail _ n)

end OwnerPatch

end DCH.Unified.Merger.PhysMergerFinal.Finish
