module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseOnSpine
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

def Aligned (τ : Params) (J : Inputs) (x : Data) :=
  Ordered x (Axis.columns τ J x) ∧
  ∀ d, Reflects τ (J.side (!d)).toFinset (J.side d).toFinset (x.family τ d)
    (History.plain x (!d)) (Axis.columns τ J x)

theorem Aligned.row (aligned : Aligned τ J x) (lab : Relabeled src x)
    (ov : SpineOverlay x h g) (pair : History.Pair τ (J.side (!b)).toFinset (J.side b).toFinset
      (x.family τ b) (x.family τ (!b)) (History.plain x (!b)) (History.plain x b))
    (mem : zz ∈ spine src) (pol : zz.polarity = !b) :
    let z := Incident.site lab.tags zz
    ∃ p q : SiteEnd (J.side (!b)).toFinset (J.side b).toFinset (x.family τ b),
      z.lo.matches τ false p ∧ z.hi.matches τ true q ∧ p.toRight.1 ≤ q.toLeft.1 ∧
      (Axis.columns τ J x).lo z = p.point.1 ∧ (Axis.columns τ J x).hi z = q.point.1 := by
  intro z
  have live : z ∈ History.plain x (!b) := by
    rw [←ov.streams,lab.spine]
    exact List.mem_filter.mpr ⟨List.mem_map_of_mem mem,beq_iff_eq.mpr pol⟩
  obtain ⟨r,mr,fit⟩ := SpineCore.Seek.row_of pair.ordinary live
  exact ⟨r.lo,r.hi,fit.low,fit.high,SiteEnd.exits_ordered _ _ (ordered_row _ mr),
    aligned.2 b z live r.lo r.hi fit.low fit.high⟩

theorem reached {u : SiteEnd S T H} :
    u.toLeft.1 ≤ u.point.1 ∧ u.point.1 ≤ u.toRight.1 := by
  cases u with
  | equality => exact ⟨le_rfl,le_rfl⟩
  | selected c => exact c.origin_mem

theorem covers_point (lab : Relabeled src x) (ov : SpineOverlay x h g)
    (aligned : Aligned τ J x) (all_ : ∀ d, History.Paired τ J x d)
    (site : OnSpine src j)
    {m : MarkerGap (J.side (!j.lane)).toFinset (J.side j.lane).toFinset (x.family τ j.lane)}
    (hit : Details τ j m) (in_ : (a.eval τ).1 ∈ m.slab)
    (cmp : CertRefine.PerturbBridge.cmp a.point j.west.vertex.point = .lt ↔
      (a.eval τ).1 < (j.west.vertex.eval τ).1) :
    ∃ z ∈ spine x, z.addr = claim j a ∧ z.polarity ≠ j.lane ∧
      (a.eval τ).1 ∈ Ico ((Axis.columns τ J x).lo z) ((Axis.columns τ J x).hi z) := by
  obtain ⟨pair⟩ := all_ j.lane
  obtain ⟨⟨p,low,lo⟩,⟨q,high,hi⟩,_⟩ := hit
  have gp := pair.strip.gp
  have dis := pair.strip.dis
  have first := Border.Sequence.retag_match (links:=lab.tags) low
  have second := Border.Sequence.retag_match (links:=lab.tags) high
  rcases site with ⟨z,mz,rfl⟩|⟨pre,z,y,tail,eq,kind,pol,rfl⟩
  · obtain ⟨u,v,lu,hv,_,cl,ch⟩ := aligned.row lab ov pair mz (by simp [Fuse.inside])
    have eu := SiteEnd.column_injective (Axis.unique gp dis first lu)
    have ev := SiteEnd.column_injective (Axis.unique gp dis second hv)
    subst p q
    have l : m.lo = u.toRight := lo
    have r : m.hi = v.toLeft := hi
    rw [MarkerGap.slab,l,r] at in_
    refine ⟨Incident.site lab.tags z,lab.spine.symm ▸ List.mem_map_of_mem mz,?_,?_,?_⟩
    · rw [claim]; split <;> rfl
    · simp [Fuse.inside,Incident.site]
    rw [cl,ch]
    exact ⟨((reached (u:=u)).2.trans_lt in_.1).le,in_.2.trans_le (reached (u:=v)).1⟩

  have mz : z ∈ spine src := by simp [eq]
  have my : y ∈ spine src := by simp [eq]
  obtain ⟨u,v,_,hv,uv,cl,ch⟩ := aligned.row lab ov pair mz (by simp [across])
  obtain ⟨c,d,lc,_,cd,dl,dh⟩ := aligned.row lab ov pair my (by simp [across,pol])
  have ev := SiteEnd.column_injective (Axis.unique gp dis first hv)
  have ec := SiteEnd.column_injective (Axis.unique gp dis second lc)
  subst p q
  have l : m.lo = v.toLeft := lo
  have r : m.hi = c.toRight := hi
  rw [MarkerGap.slab,l,r] at in_
  have same : v.point.1 = c.point.1 := by
    rw [←ch,←dl]
    apply aligned.1.adjacent (pre.map (Incident.site lab.tags)) _ _ (tail.map (Incident.site lab.tags))
    rw [lab.spine,eq,List.map_append,List.map_cons,List.map_cons]
  have center : ((across z y).west.vertex.eval τ).1 = v.point.1 := by
    cases v with
    | selected a => exact congrArg Prod.fst low.2.1
    | equality => exact (by cases kind.symm.trans low.1)
  by_cases isLeft : CertRefine.PerturbBridge.cmp a.point (across z y).west.vertex.point = .lt
  · refine ⟨Incident.site lab.tags z,lab.spine.symm ▸ List.mem_map_of_mem mz,?_,?_,?_⟩
    · rw [claim,ite_eq_left isLeft]; rfl
    · simp [across,Incident.site]
    rw [cl,ch]
    exact ⟨((reached (u:=u)).2.trans uv).trans in_.1.le,(cmp.mp isLeft).trans_eq center⟩
  refine ⟨Incident.site lab.tags y,lab.spine.symm ▸ List.mem_map_of_mem my,?_,?_,?_⟩
  · rw [claim,ite_eq_right isLeft]; rfl
  · simp [across,Incident.site,pol]
  rw [dl,dh]
  exact ⟨(center.trans same).symm.trans_le (le_of_not_gt (mt cmp.mpr isLeft)),
    in_.2.trans_le (cd.trans (reached (u:=d)).1)⟩

theorem StepInput.covered (at_ : StepInput x I j vs) (lab : Relabeled src x)
    (ov : SpineOverlay x h g) (site : OnSpine src j)
    (valid : ∀ᶠ τ in levels, Aligned τ (I τ) x ∧ ∀ d, History.Paired τ (I τ) x d) :
    Covered I x j vs := by
  intro v mv
  filter_upwards [at_,valid,less v j.west.vertex] with τ hit ok cmp
  obtain ⟨m,a,_,eq⟩ := hit
  have pos := List.mem_map_of_mem (f:=Loc.eval τ) mv
  rw [←eq] at pos
  exact covers_point lab ov ok.1 ok.2 site a (MarkerGap.mem_vertices.mp (List.mem_filter.mp pos).1).2 cmp

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
