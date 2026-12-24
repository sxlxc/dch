module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OuterJoint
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

theorem align {k : Columns} (m : Model τ A I x c) (geo : SpineCore.Geometry τ A x h k)
    (mz : z ∈ spine x) : c.lo z = k.lo z ∧ c.hi z = k.hi z := by
  have plain := m.plain mz rfl
  obtain ⟨a,b,l,u⟩ := Pin.matches_of_mem m.cert m.pad.legal plain
  have origin := geo.bounds (!z.polarity)
  have ref := m.shape.bounds (!z.polarity)
  rw [Bool.not_not] at ref origin
  obtain ⟨lo,hi⟩ := ref _ plain a b l u
  obtain ⟨one,two⟩ := origin _ plain a b l u
  exact ⟨lo.trans one.symm,hi.trans two.symm⟩

def Linked (x : Data) (tab : IncidentTable) (h : Heap) (o : OwnerRec) :=
  ∃ us vs, AtJoint x tab o us vs ∧
    ∃ row, h.lookup o.addr = some row ∧
      ∀ high, row (field high) = optPtr ((near high us vs).map SiteData.addr)

theorem linked {k : Columns} {ext : Heap} (live : LiveGraph x root base g tab)
    (logic : BareLogical x I K name) (m : Model τ A I x c)
    (geo : SpineCore.Geometry τ A x h k) (mo : o ∈ owners x)
    (saved : ∃ e ∈ upperHull A.left.toFinset, e ∈ upperHull A.right.toFinset ∧
      e.1 ∈ Ioo (o.left.eval τ).1 (o.right.eval τ).1 ∧
      ∃ pre post, spine x = pre ++ post ∧
        (∀ z ∈ pre.getLast?, z ∈ History.plain x (!o.left.side) ∧
          z.hi.kind = .equality ∧ k.hi z = e.1) ∧
        (∀ z ∈ post.head?, z ∈ History.plain x o.left.side ∧
          z.lo.kind = .equality ∧ k.lo z = e.1) ∧
        ∃ row, ext.lookup o.addr = some row ∧ row 6 = optPtr (pre.getLast?.map SiteData.addr) ∧
          row 7 = optPtr (post.head?.map SiteData.addr)) : Linked x tab ext o := by
  obtain ⟨w,desc⟩ := m.describe mo
  obtain ⟨e,el,er,within,pre,post,eq,l,r,row,lk,one,two⟩ := saved
  obtain rfl := Seek.owner_crossing_unique m live.graph mo w desc el er (Ioo_subset_Icc_self within)
  refine ⟨pre,post,location live logic m mo desc eq ?_ ?_ m.shape.nonempty,
    row,lk,fun b => by cases b; exact two; exact one⟩
  · intro z mz
    have mem : z ∈ spine x := eq.symm ▸ List.mem_append_left _ (List.mem_of_getLast? mz)
    exact (align m geo mem).2.trans (l z mz).2.2
  intro z mz
  have mem : z ∈ spine x := eq.symm ▸ List.mem_append_right _ (List.mem_of_mem_head? mz)
  exact (align m geo mem).1.trans (r z mz).2.2

theorem past (live : LiveGraph x root base g tab) (logic : BareLogical x I K name)
    (m : Model τ A I x c) {k : Columns} (geo : SpineCore.Geometry τ A x h k)
    (mo : o ∈ owners x) : Linked x tab h o := by
  obtain ⟨z,mz,own⟩ := List.mem_filterMap.mp mo
  exact linked live logic m geo mo (geo.owners z mz o own)

end OwnerPatch

end DCH.Unified.Merger.PhysMergerFinal.Finish
