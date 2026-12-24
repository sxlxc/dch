module
public import DCH.Unified.Merger.PhysMergerFinal.Fixed.Transfer
import Mathlib.Tactic

/-! Collect the two endpoint results without losing earlier stamps when subsequent rows are rewritten. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out} {z : SiteData}
  {east : Bool} {value : Word}

namespace Fixed
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
variable {v r q : State} {y x : SiteData} {g g' : Heap} {a : Enclosed w t}
  {pre post ys zs : List SiteData} {j : ℕ}

structure Result (a : Enclosed w t) (g g' : Heap) (ys zs : List SiteData) : Prop where
  work : Worklist g' zs
  keys : g'.keys = g.keys
  away : ∀ i ∉ ys.flatMap SiteData.ids, g'.lookup i = g.lookup i
  ids : zs.flatMap SiteData.ids = ys.flatMap SiteData.ids
  addr : zs.map SiteData.addr = ys.map SiteData.addr
  reserve : archiveReserve zs = archiveReserve ys
  fields : List.Forall₂ Fields ys zs
  both : List.Forall₂ (Both w) ys zs
  next : ∀ᶠ τ in levels, List.Forall₂ (Refresh.Next a g' τ) ys zs

theorem Result.empty (a : Enclosed w t) (g : Heap) : Result a g g [] [] :=
  ⟨trivial,rfl,fun _ _ => rfl,rfl,rfl,rfl,.nil,.nil,Eventually.of_forall fun _ => .nil⟩

theorem Result.cons {m : Heap}
    (orig : Refresh.Working w g (y::ys)) (upd : Updated a g m y x)
    (rec : Result a m g' ys zs) : Result a g g' (y::ys) (x::zs) := by
  have p := upd.preserved
  have nd := orig.nd
  rw [List.flatMap_cons,List.nodup_append] at nd
  have eq : Agree m g' x.ids := by
    intro i hit
    rw [p.fields.2] at hit
    exact rec.away i fun bad => nd.2.2 _ hit _ bad rfl
  have hd := eq.head (p.head _ orig.work.1)
  rw [←rec.addr] at hd
  refine ⟨⟨hd,rec.work⟩,rec.keys.trans p.keys,?_,?_,?_,?_,.cons p.fields rec.fields,
    .cons upd.both rec.both,?_⟩
  · intro i off
    rw [List.flatMap_cons,List.mem_append,not_or] at off
    exact (rec.away i off.2).trans (p.away i off.1)
  · rw [List.flatMap_cons,List.flatMap_cons,rec.ids,p.fields.2]
  · rw [List.map_cons,List.map_cons,rec.addr,p.fields.addr]
  · change siteReserve x + archiveReserve zs = siteReserve y + archiveReserve ys
    rw [rec.reserve,p.fields.reserve]
  filter_upwards [upd.next,rec.next] with τ one many
  exact .cons (eq.target one) many

theorem Result.finish (res : Result a v.heap r.heap ys zs) (work : Refresh.Working w v.heap ys)
    (head : bankRegs r 16 = DisjointCore.front (ys.map SiteData.addr)) : Swept a v r ys zs := by
  refine ⟨by rw [res.addr];exact head,
    ⟨res.work,by rw [res.ids];exact work.nd,?_,?_,by rw [res.ids];exact work.off⟩,
    res.keys,res.away,res.ids,res.addr,res.reserve,res.fields,res.both,res.next⟩
  · intro i hit
    rw [res.ids] at hit
    rw [←Finmap.mem_keys,res.keys,Finmap.mem_keys]
    exact work.live i hit
  intro i row rd
  rw [res.away _ (fun m => work.off _ m (Finmap.mem_of_lookup_eq_some rd))]
  exact work.inc _ _ rd

end Fixed
end DCH.Unified.Merger.PhysMergerFinal.Start
