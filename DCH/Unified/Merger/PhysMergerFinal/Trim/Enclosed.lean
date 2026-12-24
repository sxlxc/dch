module
public import DCH.Unified.Merger.PhysMergerFinal.Trim.Dispatch
public import DCH.Unified.Merger.PhysMergerFinal.Inward.Budget
import Mathlib.Tactic

/-! Lift the machine decision to the actual stationary queue. For a fixed
heap and search result the cut is independent of the perturbation. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open ColumnRay TwoPhaseEngine TwoPhaseEngine.Contact
open PerturbCmp PhysMergerStep Overlay Filter MergerBands
open Launch (oldInner edited oldOuter family End)
open scoped Classical

namespace Trim

theorem Choice.unique {z : SiteData} {s : State} {east : Bool} {xs ys : List Loc}
    (a : Choice z east s xs) (b : Choice z east s ys) (nd : (z.inner.map Loc.cache).Nodup) :
    xs = ys := by
  rcases a with ⟨eq,rfl⟩|⟨ne,l,v,r,cut,reg,rfl⟩ <;>
    rcases b with ⟨eq',rfl⟩|⟨ne',l',v',r',cut',reg',rfl⟩
  · rfl
  · contradiction
  · contradiction
  have same := List.inj_on_of_nodup_map nd (show v ∈ z.inner by simp [cut])
    (show v' ∈ z.inner by simp [cut']) (Word.ptr.inj (reg.symm.trans reg'))
  subst v'
  have no : z.inner.Nodup := List.Nodup.of_map _ nd
  rw [cut,List.nodup_append] at no
  have before : v ∉ l := fun m => no.2.2 _ m _ List.mem_cons_self rfl
  have after_ : v ∉ r := (List.nodup_cons.mp no.2.1).1
  obtain ⟨rfl,_,rfl⟩ := (List.append_cons_inj_of_notMem before after_).mp (cut.symm.trans cut')
  rfl

end Trim

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {pts : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p pts h f src out} (a : Enclosed w t)
  {z : SiteData} {vs : List Loc} {east back : Bool} {s : State} {τ : Params}

theorem Work.stationary_unique (w : Work root I J K G u b flip p pts h f src out) :
    ((w.data.lane (!b)).map Loc.cache).Nodup := by
  rw [w.post.model.other]
  obtain ⟨_,g⟩ := (frontSource w.post).graph
  have lane : (w.x.lane (!b)).Sublist w.x.all := by
    cases b <;> [exact List.sublist_append_right ..;exact List.sublist_append_left ..]
  have all : (w.x.all.map Loc.cache).Nodup :=
    (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp
      (List.nodup_append.mp (List.nodup_cons.mp g.unique).2).1).1).1).2.1
  exact all.sublist (lane.map _)

theorem Work.bound_mem (mem : z ∈ stream false w.hist)
    (e : Slab τ (frontSource w.post)) {i : End w τ}
    (m : (Trim.bound z east).matches τ (!east) i) :
    (Trim.bound z east).vertex ∈ w.data.lane (!b) := by
  have here := upperVertices_subset _ (Trim.old_vertex m).1
  have old : (Trim.bound z east).vertex ∈ w.x.all := by
    obtain ⟨l,r⟩ := w.bound_sources mem
    unfold Trim.bound
    split <;> assumption
  have other : (Trim.bound z east).vertex ∉ w.x.lane b := by
    intro bad
    have hit := List.mem_map_of_mem (f:=Loc.eval τ) bad
    rw [show (w.x.lane b).map (Loc.eval τ) = _ from (e.cert.directions b).source] at hit
    exact Finset.disjoint_left.mp e.fr.oldDis here (List.mem_toFinset.mpr hit)
  rw [w.post.model.other]
  cases b <;> simp only [Data.all,List.mem_append,Bool.not_false,Bool.not_true] at old other ⊢ <;> tauto

include a

theorem Enclosed.contact_choice (mem : z ∈ stream false w.hist) :
    ∀ᶠ τ in levels, ∀ i j : End w τ, z.lo.matches τ false i → z.hi.matches τ true j →
      ∀ (back : Bool) (e : EdgeEquality (oldInner w τ) (edited w τ) (family w τ))
        (s : State) (q : Exact.Query),
      let x := if back then j.point.1 else i.point.1
      let y := if back then i.point.1 else j.point.1
      axis (!back) e.point.1 ∈ Set.Ioc (axis (!back) x) (axis (!back) y) →
      Contact.Result w.ext (!back) τ (w.data.lane (!b)) (w.data.lane b) (edited w τ) e s q →
      ∃ vs, Trim.Choice z (!back) s vs ∧
        vs.map (Loc.eval τ) = Trim.band (!back) (oldInner w τ) e.point.1 y ∧
        (between (!back) (oldInner w τ) x e.point.1).card ≤ z.inner.length - vs.length := by
  filter_upwards [w.ordered] with τ data
  obtain ⟨a',_,_,_,_,_,order,_⟩ := data
  obtain ⟨l,r,_,_,_,low,high,shape⟩ := order.stationary_band mem
  intro i j lo hi back e s q x y range res
  have sameL := Cursor.same_column a'.fr.oldGP a'.fr.oldDis a'.fr.oldGP a'.fr.oldDis lo low
  have sameR := Cursor.same_column a'.fr.oldGP a'.fr.oldDis a'.fr.oldGP a'.fr.oldDis hi high
  rw [←sameL,←sameR] at shape
  have sub : z.inner ⊆ w.data.lane (!b) := by
    rw [w.post.model.other]; exact (a.stationary mem).inner.subset
  have m : (Trim.bound z (!back)).matches τ (!(!back)) (if back then j else i) := by
    cases back <;> [exact lo;exact hi]
  rw [show x = (if back then j else i).point.1 by cases back <;> rfl]
  apply Trim.choice res (a'.chains _).order w.stationary_unique sub
    (Work.bound_mem mem a'.toSlab m) m _ _ range.2
  · cases back <;> exact shape
  cases back <;> exact range.1

theorem Enclosed.dispatch_runs (mem : z ∈ stream false w.hist)
    (same : s.heap = t.heap) (cur : bankRegs s 0 = .ptr z.addr)
    (choose : Trim.Choice z east s vs)
    (open_ : bankRegs s 7 ≠ .ptr (Trim.bound z east).vertex.cache → z.closed = false) :
    ∃ xs ys, w.sites = xs ++ z::ys ∧
    ∃ end_ k y, (Trim.dispatch east).Runs s end_ k s.size ∧
      Hardware.Audited (Trim.dispatch east) s end_ k s.size ∧
      Trim.Keep s end_ ∧ end_.reg (port 0) = .ptr z.addr ∧ y.inner = vs ∧
      Trim.Change s end_ z y east (.ptr a.left.addr) (.ptr a.right.addr) ∧
      StampedPayload w.x (!b) end_.heap y (.ptr a.left.addr) (.ptr a.right.addr) ∧
      Worklist end_.heap (xs ++ y::ys) ∧ ((xs ++ y::ys).flatMap SiteData.ids).Nodup ∧
      k + coreOracleCost * (z.inner.length - y.inner.length) +
        archiveReserve (xs ++ y::ys) ≤ archiveReserve w.sites + 7 := by
  have mz : z ∈ w.sites := (collect w.hist).symm.subset (List.mem_append_left _ mem)
  obtain ⟨xs,ys,queue⟩ := List.append_of_mem mz
  obtain ⟨_,graph⟩ := (frontSource w.post).graph
  have pay := a.stationary mem
  have uniq := Trim.cache_unique graph pay.inner
  obtain ⟨rest,core,sp,frame,keys,_,_,_,work⟩ := a.frame
  refine ⟨xs,ys,queue,?_⟩
  rw [queue]
  apply Trim.dispatch_runs cur choose open_ (same.symm ▸ pay) uniq
  · rw [same,←queue];exact work
  · rw [←queue];exact w.unique
  intro i hit
  rw [same,sp.eq,frame.eq]
  rw [←queue] at hit
  exact Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr
    (.inl (Finmap.mem_keys.mp (keys.symm ▸ List.mem_toFinset.mpr hit)))))

end DCH.Unified.Merger.PhysMergerFinal.Start
