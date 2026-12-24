module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseSubset
public import DCH.Unified.Merger.PhysMergerFinal.Border.Untouched
import Mathlib.Tactic


@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical

open Historical DisjointCoreWindow
set_option maxHeartbeats 600000
variable {S T : Finset Point} {H R : Finset Shortcut}
  {ss us : List SiteData} {τ : Params} {m : MarkerGap S T H} {z : Point}

open Set Overlay GuardIndex
variable {K N : Finset Shortcut} {E F : Finset Point} {Z : Set ℝ}
  {gs : List (MarkerGap S T H)} {α β : ℝ}


open MarkerGap Exchange
variable {x dst : Data} {d : Bool} {js : List Fuse.Job} {j : Fuse.Job} {M : Finset Shortcut}


variable {y src old : Data} {J : Inputs} {I : Params → Inputs}

open SpineCore SpineCore.Init
variable {ps qs : List SiteData} {g h : Heap} {vs : List Loc} {a : Loc}

variable {b : Bool} {zz : SiteData} {w : ℝ}

variable {p q r : SiteEnd S T H} {tab : CandidateTable S} {s : Sites tab p q}
  {V : Finset Point} {ms : List SiteData}
  {hs : List (MarkerGap S T H)}

variable {view : SpliceView} {left right : Point} {w : SiteData}
  {prev : List (MarkerGap V T H)}

def Was (gs : List (MarkerGap V T H)) (a b : Point) :=
  a.1 < b.1 → ∃ m ∈ gs, a = m.lo ∧ b = m.hi

def Inherited (τ : Params) (S : Finset Point) (gs : List (MarkerGap V T H)) (w : SiteData) :=
  ∃ p q : SiteEnd S T H,
    w.lo.matches τ false p ∧ w.hi.matches τ true q ∧
    Was gs p.toRight q.toLeft ∧ Was gs p.toLeft p.toRight ∧ Was gs q.toLeft q.toRight

theorem own_was (s : Sites tab p q) (u : SiteEnd S T H) (mem : u ∈ p :: s.records) :
    Was s.markerGaps u.toLeft u.toRight := by
  have sub : u.own ⊆ s.markerGaps := by
    induction s with
    | done => obtain rfl := List.mem_singleton.mp mem;exact List.Subset.refl _
    | step cell rest ih =>
      rw [Sites.markerGaps]
      rcases List.mem_cons.mp mem with rfl|m
      · exact fun _ hit => List.mem_append_left _ (List.mem_append_left _ hit)
      exact fun _ hit => List.mem_append_right _ (ih m hit)
  cases u with
  | equality => exact fun w => (lt_irrefl _ w).elim
  | selected c =>
    intro lt
    change c.left.1 < c.right.1 at lt
    exact ⟨⟨c.left,c.right,.point c⟩,sub (by simp [SiteEnd.own,MarkerSchedule.emit,lt]),rfl,rfl⟩

theorem cell_was (s : Sites tab p q) {r : Exchange.Record tab T H} (mem : r ∈ Exchange.inside s) :
    Was s.markerGaps r.lo.toRight r.hi.toLeft := by
  induction s with
  | done => contradiction
  | @step u v w cell rest ih =>
    rw [Sites.markerGaps]
    cases cell with
    | reverse => exact fun lt => (ih mem lt).imp fun _ e => ⟨List.mem_append_right _ e.1,e.2⟩
    | forward _ _ arc sound width =>
      rcases List.mem_cons.mp mem with rfl|hit
      · intro lt
        change u.toRight.1 < v.toLeft.1 at lt
        exact ⟨⟨u.toRight,v.toLeft,sound.1.some⟩,List.mem_append_left _ (List.mem_append_right _
          (by simp [Historical.Cell.markerGaps,SiteEnd.between,MarkerSchedule.emit,lt])),rfl,rfl⟩
      exact fun lt => (ih hit lt).imp fun _ e => ⟨List.mem_append_right _ e.1,e.2⟩

theorem carry (wing : ReverseWing view V S left right d) (z : SiteEnd V T H)
    (off : ReverseWing.Before (l:=left) (r:=right) (d:=d) z.point.1)
    {e : BoundRec} {high : Bool} (bound : e.matches τ high z) (tags : Relabel.Links) :
    ∃ u : SiteEnd S T H, (Incident.bound tags e).matches τ high u ∧
      u.toLeft = z.toLeft ∧ u.toRight = z.toRight := by
  refine ⟨wing.endpoint z off,Border.Sequence.retag_match
    (Border.wing_bound wing off (wing.same_end z off).point.symm bound),?_⟩
  cases z with
  | equality => exact ⟨rfl,rfl⟩
  | selected c => exact ⟨wing.left_exit c off,wing.right_exit c off⟩

open SpineCore.Seek
theorem received (a : History.Pair τ V T H R ss us) (mw : w ∈ ss)
    {c : SpineCore.Columns} (ref : Reflects τ V T H ss c)
    (wing : ReverseWing view V S left right d)
    (lo : ReverseWing.Before (l:=left) (r:=right) (d:=d) (c.lo w))
    (hi : ReverseWing.Before (l:=left) (r:=right) (d:=d) (c.hi w))
    (tags : Relabel.Links) :
    Inherited τ S a.archive.markerGaps (Incident.site tags w) := by
  obtain ⟨t,mt,trace⟩ := row_of a.ordinary mw
  obtain ⟨l,r⟩ := ref _ mw _ _ trace.low trace.high
  rw [l] at lo
  rw [r] at hi
  obtain ⟨u,mu,l₁,r₁⟩ := carry wing t.lo lo trace.low tags
  obtain ⟨v,mv,l₂,r₂⟩ := carry wing t.hi hi trace.high tags
  refine ⟨u,v,mu,mv,?_⟩
  rw [l₁,r₁,l₂,r₂]
  exact ⟨cell_was _ mt,own_was _ _ (FourHits.first_record _ mt),
    own_was _ _ (List.mem_cons_of_mem _ (recorded _ mt))⟩

theorem Stayed.was (stay : Stayed ss j)
    (rows : ∀ z ∈ ss, Inherited τ S prev z)
    (new_ : History.Pair τ S T H K ps us)
    (mem : j ∈ jobs ps) (hit : Details τ j m) : Was prev m.lo m.hi := by
  have unique {a b : SiteEnd S T H} {k : Bool} {e : BoundRec}
      (u : e.matches τ k a) (v : e.matches τ k b) : a = b :=
    SiteEnd.column_injective (Axis.unique new_.strip.gp new_.strip.dis u v)
  obtain ⟨z,mz,left|⟨own,how⟩⟩ := stay
  · subst j
    obtain ⟨p,q,low,high,between,_⟩ := rows z mz
    obtain ⟨⟨u,hu,l⟩,⟨v,hv,r⟩,_⟩ := hit
    have one := unique hu low
    have two := unique hv high
    rw [l,r,one,two]
    exact between
  obtain ⟨u,west,east⟩ := common_end _ new_.ordinary mem own
  obtain ⟨⟨v,lo,l⟩,⟨w,hi,r⟩,_⟩ := hit
  rw [own] at lo hi l r
  have low := unique lo west
  have high := unique hi east
  rw [l,r,low,high]
  change Was prev (SiteEnd.selected u).toLeft (SiteEnd.selected u).toRight
  obtain ⟨p,q,lp,hq,_,one,two⟩ := rows z mz
  rcases how with w|e
  · rw [w] at west
    rw [unique west hq]
    exact two
  rw [e] at east
  rw [unique east lp]
  exact one

theorem subset_plan (new_ : History.Pair τ S T H K (ps ++ ms ++ qs) us)
    (rows : ∀ z ∈ ps ++ qs, Inherited τ S prev z) :
    ∃ hs, List.Sublist hs new_.archive.markerGaps ∧ DurableList τ new_.archive.markerSet (jobs ms) hs ∧
      ∀ m ∈ new_.archive.markerGaps, Was prev m.lo m.hi ∨ ∃ n ∈ hs, n.lo = m.lo ∧ n.hi = m.hi := by
  have all_ := DurableList.all_pair new_
  obtain ⟨hs,le,run⟩ := all_.restrict (jobs_sublist ps ms qs)
  refine ⟨hs,le,run,?_⟩
  intro m mm
  obtain ⟨j,mj,d⟩ := all_.covers.contributed mm
  by_cases here : j ∈ jobs ms
  · exact .inr (run.covers.pending here d new_.strip.gp new_.strip.dis (new_.archive.schedule.width _ mm))
  exact .inl ((from_sides ps ms qs mj here).was rows new_ mj d)

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
