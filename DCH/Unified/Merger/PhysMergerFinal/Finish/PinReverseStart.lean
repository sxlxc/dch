module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinReach
import Mathlib.Tactic

/-! The right endpoint of the upper edge at the old crossing precedes every candidate pin. -/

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
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)

open Overlay Historical PhysMergerStep
open CertRefine.Seed (Contains)
open DisjointCoreBack.Hull
open Start.Probe (TableWidth TableMem)
open TwoPhaseEngine.FrontWire (Source Load)
namespace PinUndo
variable {d : Bool} {z : SiteData} {τ : Params}

open TieBookWrapper (Row)
variable {m : Reader} {vs' : View} {v : Loc} {g before : Heap}
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

open PinCourse Set SpineCore.Init
variable {x : Data} {w : Loc} {t : Params} {A : Inputs} {c : Columns}

theorem reverse_kind (mz : z ∈ job.rows.map Prod.snd) (eq : z.polarity = b) :
    z.lo.kind = .equality := by
  obtain ⟨_,ctx,_,same,_⟩ := job.ordered.exists
  obtain ⟨⟨flag,z⟩,mem,rfl⟩ := List.mem_map.mp mz
  rw [←same] at mem
  have side : z.polarity = if flag then b else !b :=
    (ctx.toSlab.archive (d:=flag) (z:=z)
      (List.mem_map.mpr ⟨(flag,z),List.mem_filter.mpr ⟨mem,by simp⟩,rfl⟩)).2.2
  have active : flag = true := by
    cases flag
    · cases b <;> simp_all
    rfl
  subst flag
  obtain ⟨band,_,hist⟩ := Seek.row_of ctx.aligned mem
  cases band with
  | ordinary o => cases o <;> contradiction
  | reversed i j =>
    cases i <;> cases j <;> simp only [HistoricalRow] at hist
    obtain ⟨_,_,_,_,_,lo,_⟩ := hist
    exact lo.1

theorem ordered_seed (model : Cross.Model t A I x c) {l : Line}
    (mz : z ∈ spine x) (side : z.polarity = d)
    (kind : z.lo.kind = .equality) (ml : l ∈ z.lo.line)
    (mem : v ∈ x.lane (!d)) (pos : (v.eval t).1 ∈ Ico (c.lo z) (c.hi z)) :
    c.lo z ≤ (l.b.eval t).1 ∧ (l.b.eval t).1 ≤ (v.eval t).1 := by
  have pl := model.plain mz side
  obtain ⟨a,q,match_,other⟩ := Pin.matches_of_mem model.cert model.pad.legal pl
  have ref := model.shape.bounds (!d)
  rw [Bool.not_not] at ref
  have lo := (ref z pl _ _ match_ other).1
  cases a with
  | selected k => exact Kind.noConfusion (kind.symm.trans match_.1)
  | equality i =>
    obtain ⟨_,_,line,ls,adj,seg⟩ := match_
    have same := Option.some.inj ((show z.lo.line = some line from ls).symm.trans ml)
    subst line
    have upper := Selective.vertex model mem
    obtain ⟨pair⟩ := model.strip d
    obtain ⟨rev,hit⟩ := pair.strip.toGeometry.cross pair.strip.lo pair.strip.hi i (pair.range i)
    have ne : (v.eval t).1 ≠ i.point.1 := by rw [←hit];exact rev.no_vertex upper
    have col : i.point.1 ∈ Icc (l.a.eval t).1 (l.b.eval t).1 := by
      obtain ⟨r,s,hr,hs,one,e⟩ := seg
      have eq : i.point.1 = r * (l.a.eval t).1 + s * (l.b.eval t).1 := congrArg Prod.fst e.symm
      rw [eq]
      have le := adj.2.2.1.le
      constructor
      · calc
          _ = r * (l.a.eval t).1 + s * (l.a.eval t).1 := by rw [←add_mul,one,one_mul]
          _ ≤ _ := by gcongr
      · calc
          _ ≤ r * (l.b.eval t).1 + s * (l.b.eval t).1 := by gcongr
          _ = _ := by rw [←add_mul,one,one_mul]
    change c.lo z = i.point.1 at lo
    exact ⟨lo.le.trans col.2,adj.2.2.2 _ upper (col.1.trans_lt ((lo.symm.le.trans pos.1).lt_of_ne ne.symm))⟩

end PinUndo
end DCH.Unified.Merger.PhysMergerFinal.Finish
