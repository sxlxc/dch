module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseRunning
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseActions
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

theorem Details.same {n : MarkerGap S T H}
    (a : Details τ j m) (b : Details τ j n)
    (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T) :
    m.lo = n.lo ∧ m.hi = n.hi := by
  obtain ⟨⟨p,lp,l⟩,⟨q,hq,r⟩,_⟩ := a
  obtain ⟨⟨p',lp',l'⟩,⟨q',hq',r'⟩,_⟩ := b
  have one := SiteEnd.column_injective (SpineCore.Init.Axis.unique gp dis lp lp')
  have two := SiteEnd.column_injective (SpineCore.Init.Axis.unique gp dis hq hq')
  rw [l,l',r,r',one,two]
  exact ⟨rfl,rfl⟩

theorem Running.details (p : Running τ J old src x (j::js)) :
    ∃ m : MarkerGap (J.side (!j.lane)).toFinset (J.side j.lane).toFinset (x.family τ j.lane),
      Details τ j m ∧ m.lo.1 ≤ m.hi.1 := by
  have next := p.progress j.lane
  simp only [directed,List.filter_cons,beq_self_eq_true,ite_true] at next
  obtain ⟨m,_,a,b,_⟩ := next.step
  exact ⟨m,a,b⟩

theorem Running.step (p : Running τ J old src x (j::js))
    {m : MarkerGap (J.side (!j.lane)).toFinset (J.side j.lane).toFinset (x.family τ j.lane)}
    (at_ : Details τ j m) (lab : Relabeled src x)
    (family : dst.family τ j.lane = effect (x.family τ j.lane) m)
    (side : ∀ b, j.lane ≠ b → dst.family τ b = x.family τ b) :
    Running τ J old src dst js ∧
    ∃ E, Exits τ x j.lane (J.side j.lane).toFinset E ∧ ∀ z ∈ E, z.1 ∉ m.slab := by
  have cur := p.progress j.lane
  simp only [directed,List.filter_cons,beq_self_eq_true,ite_true] at cur
  obtain ⟨u,E,detail,_,exits,clear,next⟩ := cur.step
  obtain ⟨pair⟩ := p.original j.lane
  obtain ⟨l,h⟩ := detail.same at_ pair.strip.gp pair.strip.dis
  have same := same_effect l h (fun _ _ => .refl)
  refine ⟨⟨p.original,?_⟩,E,exits.renew lab,by rw [slab,←l,←h];exact clear⟩
  intro b
  by_cases e : j.lane = b
  · subst b
    rw [family,←same]
    exact next
  rw [side b e]
  have other := p.progress b
  simpa [directed,e] using other

open AdjacentRun Chord
variable {g k h : Heap} {root ticks : ℕ} {pre vs tail : List Loc} {gone : List Cut} {mem : Mem}
def StepInput (x : Data) (I : Params → Inputs) (j : Job) (vs : List Loc) :=
  ∀ᶠ τ in levels, ∃ m : Opening x I j.lane τ, Details τ j m ∧ m.lo.1 ≤ m.hi.1 ∧
    m.eligible (protectedCuts m) = vs.map (Loc.eval τ)

theorem StepInput.eligible (a : StepInput x I j vs) : Eligible x I j.lane vs := by
  filter_upwards [a] with τ hit
  obtain ⟨m,_,_,fit⟩ := hit
  exact ⟨m,fit⟩

def InPlay (I : Params → Inputs) (old src x : Data) (js : List Job) :=
  ∀ᶠ τ in levels, (I τ).Legal ∧ (∀ d, Tracked x (I τ) τ d) ∧ Running τ (I τ) old src x js

theorem InPlay.tick (p : InPlay I old src x (j::js)) (lab : Relabeled src x)
    (ord : ArchiveNames.Ordinary x) (cross : ArchiveNames.Crossings x)
    (lane : x.lane j.lane = pre ++ vs ++ tail) (at_ : StepInput x I j vs)
    (gone_ : Processed x (rinse h vs) root j.lane vs dst g mem gone) :
    InPlay I old src dst js ∧ SafeLines x gone := by
  have inc : vs ⊆ x.lane j.lane := fun _ m => by simp [lane,m]
  have geo := gone_.geometry (I:=I) (p.mono fun _ q => ⟨q.1,q.2.1⟩) lane at_.eligible
  suffices ∀ᶠ τ in levels, ((I τ).Legal ∧ (∀ d, Tracked dst (I τ) τ d) ∧
      Running τ (I τ) old src dst js) ∧ SafeLines x gone from
    ⟨this.mono fun _ t => t.1,this.exists.choose_spec.2⟩
  filter_upwards [p,at_,geo] with τ prev use changed
  obtain ⟨m,detail,_,fit⟩ := use
  obtain ⟨next,E,exits,clear⟩ := prev.2.2.step detail lab (changed.2.2.2 m fit) changed.2.2.1
  exact ⟨⟨prev.1,changed.2.1,next⟩,
    gone_.safe prev.1 (prev.2.1 _) inc fit exits clear ord cross⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
