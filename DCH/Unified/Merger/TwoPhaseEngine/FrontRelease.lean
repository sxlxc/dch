module
public import DCH.Unified.Merger.TwoPhaseEngine.FrontBudget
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

def releasePatchAfter (code : SweepCode) : SweepCode :=
  .seq (Banks.right (R_win+R_tp) R_tp (port 27)) code
    (RegisterMap.program releasePaddedRoutine (Banks.right (R_win+R_tp) R_tp))

/-- Discharge a live patch in the sweep's last bank, keeping both other
register banks and the rest of the heap exactly. -/
theorem releasePatchAfter_runs {code : SweepCode} {init : SweepState}
    {v : Store (R_win+R_tp) 10} {z : State} {o : Heap} {q k cap : ℕ}
    (run : code.Runs init (Banks.store v.reg z.reg z.heap) k cap)
    (sp : Split z.heap o v.heap) (pad : Padded z vs q o) :
    ∃ w : State, let out := Banks.store v.reg w.reg v.heap
      let cost := k+1+C_col_free*(1+vs.length)
      (releasePatchAfter code).Runs init out cost cap ∧
        SweepAudit (releasePatchAfter code) init out cost cap ∧ w.heap = v.heap := by
  obtain ⟨w,rel,hp⟩ := releasePaddedRoutine_runs pad sp.eq sp.sep
  have finish := Banks.right_runs (a:=v.reg) (b:=z.reg) (h:=z.heap) rel
  rw [hp] at finish
  have go := (Routine.seq_runs (Banks.right (R_win+R_tp) R_tp (port 27)) run finish).mono
    le_rfl (max_le le_rfl (show z.size ≤ cap from run.output_size))
  exact ⟨w,go,sweep_audit go,hp⟩

include post
/-- Open the mixed queue and run the full allocation and release of the
patch. This checkpoint leaves just the open queue and its caller. -/
theorem frontPatchRelease_runs (legal : J.Legal) :
    let patch := (frontSource post).patch
    let start := frontSweep t patch.west patch.east
    let cap := t.size + C_tp_space*(1+xs.length)
    let prog := releasePatchAfter (orderedPatch b)
    ∃ (v : Opening.Mem) (y w : State), ∃ hist m gone g k,
      let out := Banks.store (Banks.store v.reg y.reg y.heap).reg w.reg y.heap
      prog.Runs start out k cap ∧ SweepAudit prog start out k cap ∧
      ReleasesAll (openStationary b) (frontRoute t) v 4667 t.size gone ∧
      Split out.heap g (ext ∪ f) ∧ SpineFront.SurvivingCutPins data out.heap ∧
      g.keys = ((hist.map Prod.snd).flatMap SiteData.ids).toFinset ∧
      ((hist.map Prod.snd).flatMap SiteData.ids).Nodup ∧ Worklist out.heap (hist.map Prod.snd) ∧
      SpineFront.workFront flip xs + k +
        archiveReserve (data.both.filter fun z => z.owner.isNone) +
        archiveReserve (hist.map Prod.snd) ≤
        x.reserve + SpineFront.C_front*(1+xs.length) + surcharge m +
          (4946 + (TaggedBuild.rate+C_col_free)*(3+xs.length)) ∧
      m ≤ 4 * (((stream false rows).map fun z => z.entries.length).sum + 24) ∧
      ∀ᶠ τ in levels, ∃ e : Stage2Input τ (frontSource post),
        e.state = frontState t ∧ e.rows = rows ∧ e.owned = owned ∧ e.ext = ext ∧
        e.frame = ext ∪ f ∧ OpenOrder e.toEngineInput v y hist m gone ∧
        (JoinedColors e.w.faces.part.live (e.sites.map reset) →
          OpeningHistory τ e.w.faces.part.live (hist.map Prod.snd)) := by
  intro patch start cap prog
  obtain ⟨v,y,z,hist,m,gone,g,o,q,k,run,_,rel,sp,pad,part,_,keys,nd,_,bill,spec⟩ :=
    frontOrderedPatch_runs post legal
  have wide := run.mono le_rfl (Nat.add_le_add_left (patch_space xs) t.size)
  obtain ⟨w,total,audit,_⟩ := releasePatchAfter_runs (v:=Banks.store v.reg y.reg y.heap) wide sp pad
  obtain ⟨_,e,_,eq,_,_,_,order,_⟩ := spec.exists
  have charge := front_open_budget post (e:=e) (k:=k+1+C_col_free*(1+patch.rows.length))
    (extra:=4946 + (TaggedBuild.rate+C_col_free)*(3+xs.length)) eq order
  suffices paid : k+1+C_col_free*(1+patch.rows.length) + archiveReserve (stream false hist) ≤
      archiveReserve (stream false rows) + surcharge m +
        (4946 + (TaggedBuild.rate+C_col_free)*(3+xs.length)) by
    refine ⟨v,y,w,hist,m,gone,g,_,total,audit,rel,part,?_,keys,nd,order.work,
      (charge paid).1,(charge paid).2,spec⟩
    have caller : Split (ext ∪ f) ext f := ⟨rfl,post.disjoint⟩
    have sub : CertRefine.Seed.Contains ext y.heap :=
      fun _ _ rd => included part.eq part.sep _ _ (caller.read rd)
    intro d c mc
    obtain ⟨⟨l,r⟩,a,b,br,⟨u,v,lu,lv,ua,vb⟩,row,lk,fields⟩ := post.pins d c mc
    exact ⟨⟨sub _ _ l,sub _ _ r⟩,a,b,br,⟨u,v,sub _ _ lu,sub _ _ lv,ua,vb⟩,
      row,sub _ _ lk,fields⟩
  rw [patch.length,Nat.add_mul,←Nat.add_assoc 1 2,show 1+2 = 3 from rfl]
  omega

end DCH.Unified.Merger.TwoPhaseEngine
