module
public import DCH.Unified.Merger.TwoPhaseEngine.MixedDrain
public import DCH.Unified.Merger.TwoPhaseEngine.StageSpace
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {r : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f owned ext : Heap}
  {s t : SpineFront.FrontMem} {a : Anchors} {x data : Data} {lo hi : Loc}
  {rows : List (Bool × SiteData)} {l right : List ℕ} {vs : List Loc}
  (post : SpineFront.PostFront r I J K G u u' b flip p xs h f s t owned ext x data
    a lo hi rows l right vs)

open ColumnRay MergerBands RetireQueue SideQueue Opening

include post

def Mixed.Ordered (v : Opening.Mem) (y : State) (hist : List (Bool × SiteData))
    (m : ℕ) (gone : Finset ℕ) :=
  ∀ᶠ τ in levels, ∃ e : Stage2Input τ (frontSource post),
    e.state = frontState t ∧ e.rows = rows ∧ e.owned = owned ∧ e.ext = ext ∧
    e.frame = ext ∪ f ∧ OpenOrder e.toEngineInput v y hist m gone ∧
    (JoinedColors e.w.faces.part.live (e.sites.map reset) →
      OpeningHistory τ e.w.faces.part.live (hist.map Prod.snd))

def Mixed.Valid (rays picks : ℕ) :=
  ∀ v y z hist m gone g o q, Mixed.Ordered post v y hist m gone →
    Split z.heap o y.heap → Padded z (frontSource post).patch.rows q o →
    Split y.heap g (ext ∪ f) → SpineFront.SurvivingCutPins data z.heap →
    g.keys = ((hist.map Prod.snd).flatMap SiteData.ids).toFinset →
    ((hist.map Prod.snd).flatMap SiteData.ids).Nodup → Worklist z.heap (hist.map Prod.snd) →
    Mixed.Safe (Mixed.load b y z.heap) (hist.map Prod.snd) o
      (stageCap I xs f) rays picks

structure Mixed.Pass (rays picks : ℕ) (v : Opening.Mem) (y z result : State)
    (hist : List (Bool × SiteData)) (m : ℕ) (gone : Finset ℕ) (res : Phase.Queue) : Prop where
  ordered : Mixed.Ordered post v y hist m gone
  drained : Mixed.Drained (Mixed.load b y z.heap) (hist.map Prod.snd) result res rays picks
  opened : ReleasesAll (openStationary b) (frontRoute t) v 4667 t.size gone
  small : 1 ≤ hist.length ∧ hist.length ≤ 24
  blank : saved result (cell 31) = .nil
  retired : saved result (cell 29) = .nil
  directory : saved result (cell 33) = .nil
  volume : m ≤ 4 * (((stream false rows).map fun z => z.entries.length).sum + 24)

/-- Run every turn of the mixed queue with the padded tree live. The
separation invariant lets the last bank release that tree after the drain. -/
theorem phaseOneEngine_runs (legal : J.Legal) {rays picks : ℕ} (safe : Mixed.Valid post rays picks) :
    let patch := (frontSource post).patch
    let start := frontSweep t patch.west patch.east
    let cap := stageCap I xs f
    ∃ (v : Opening.Mem) (y z result w : State), ∃ hist m gone res k,
      let out := Mixed.state v result w
      (phaseOneRoutine b).Runs start out k cap ∧ SweepAudit (phaseOneRoutine b) start out k cap ∧
      Mixed.Pass post rays picks v y z result hist m gone res ∧
      (∃ i ≤ k, Mixed.visit.Runs (Mixed.load b y z.heap) result i cap ∧
        Mixed.Ledger (hist.map Prod.snd) res i ∧
        SpineFront.workFront flip xs + (k-i) +
          (archiveReserve (hist.map Prod.snd) + archiveReserve (data.both.filter fun z => z.owner.isNone)) ≤
          x.reserve + (SpineFront.C_front*(1+xs.length) + surcharge m +
            (4969 + (TaggedBuild.rate+C_col_free)*(3+xs.length)))) ∧
      (∃ o, Split result.heap o w.heap ∧ ∃ q, Padded z patch.rows q o) ∧
      SpineFront.workFront flip xs + k + archiveReserve (data.both.filter fun z => z.owner.isNone) +
        archiveReserve res.done + extra_core*res.picked ≤
        x.reserve + SpineFront.C_front*(1+xs.length) + surcharge m +
          (4969 + (TaggedBuild.rate+C_col_free)*(3+xs.length)) +
          C_tp*(1+hist.length+res.tested+res.picked) := by
  intro patch start cap
  obtain ⟨v,y,z,hist,m,gone,g,o,q,k,run,_,rel,sp,pad,part,pins,keys,nd,work,bill,spec⟩ :=
    frontOrderedPatch_runs post legal
  have ok := safe v y z hist m gone g o q spec sp pad part pins keys nd work
  have wide := run.mono le_rfl (stage_patch_space post)
  obtain ⟨result,res,rest,i,steps,drained,sep,drain,ledger,cost⟩ := Mixed.program_runs wide ok
  obtain ⟨w,total,audit,hp⟩ := releasePatchAfter_runs (v:=Banks.store v.reg result.reg rest)
    (z:=⟨z.reg,result.heap⟩) steps sep pad
  obtain ⟨_,e,_,eq,_,_,_,order,_⟩ := spec.exists
  have charge := front_open_budget post (e:=e) (k:=k) (extra:=4945+TaggedBuild.rate*(3+xs.length))
    eq order (by omega)
  rw [←hp] at total audit
  change w.heap = rest at hp
  rw [←hp] at sep
  rw [List.length_map] at cost
  have length : hist.length = rows.length :=
    order.aligned.length_eq.symm.trans (e.aligned.length_eq.trans (congrArg List.length eq))
  have small : 1 ≤ hist.length ∧ hist.length ≤ 24 := by rw [length];exact post.small
  have blank : saved result (cell 31) = .nil :=
    drained.reach.registers.fixed _ (by decide) (by decide) |>.trans (Function.update_self ..)
  obtain ⟨_,_,_,_,_,_,retired,dir⟩ := Mixed.loaded b y z.heap
  have := charge.1
  refine ⟨v,y,z,result,w,hist,m,gone,res,_,total,audit,⟨spec,drained,rel,small,blank,
    (drained.reach.registers.fixed _ (by decide) (by decide)).trans retired,
    (drained.reach.registers.fixed _ (by decide) (by decide)).trans dir,charge.2⟩,
    ⟨i,by omega,drain,ledger,?_⟩,⟨o,sep,q,pad⟩,?_⟩
  all_goals
    rw [(frontSource post).patch.length,Nat.add_mul,←Nat.add_assoc 1 2,show 1+2 = 3 from rfl]
    omega

end DCH.Unified.Merger.TwoPhaseEngine
