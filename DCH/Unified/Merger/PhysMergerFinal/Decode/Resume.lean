module
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Forest
import Mathlib.Tactic

/-! Compose the postfix records and the very same reports used for event,
pricing and released-site accounting, in each of the three scan turns. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Decode
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion Refine
open FingerTree24Mut (Step)

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {W : EdgeWindows S (discretize T H)} {s v : State} {g h f : Heap} {b : Bool}
  {z : SiteData} {p q : Word} {j : Job S T H} {d : BandJob} {i : ℕ}
open GuardWindowBridge Schedule
variable {e f' : EdgeEquality S T H}
  {js more : List (Job S T H)} {os xs ys : List Op}
  {rs : List (Report S T H)} {bs : List (StoredBand S T H)}

open MergerCharges CertRefine SymbolicApply
variable {sd : Bool} {t : State} {x : Data} {w : Word}
  {start : Point} {c : PointCertificate S T H} {done : List SiteData}
  {events : List Event} {q : PayloadQuery j.state j.a j.d}

def Resume (τ : Params) (events now : List Event) (W : EdgeWindows S (discretize T H)) (js more : List (Job S T H)) (cost : ℕ)
    (before after_ : List SiteData) (o : Op) :=
  ∀ os ys later, Forest τ W more os ys → Emissions τ now later ys →
    ∃ zs, Forest τ W js (os ++ [o]) zs ∧ Emissions τ events later zs ∧
    (∀ out, FrontRows τ after_ out ys → FrontRows τ before out zs) ∧
    js.length + 2*decisions zs = 1 + (more.length + 2*decisions ys) ∧
      ∀ n total, Priced n ys total → Priced (n+1) zs (cost+total)

theorem resume_selected {id : ℕ} {y z : SiteData} (free : q.colors.Uncolored (i+1))
    (fit : Fits j c i free.real.2)
    (cur : start ∈ ClippedChain T ∅ ∧ start.1 ≤ (j.state.rows.get i free.real.2).p.1) :
    Resume τ events events W (j::js) (eastJob j c i free.real.2 z :: westJob j c i free.real.2 y :: js)
      (87 + classifyFee T H start c.origin + normalCost c) done done (.select id) := by
  rintro os ys later reports emitted
  cases reports with
  | cons right rightO tail =>
    cases tail with
    | cons left leftO rest =>
      refine ⟨(_,_)::_,by simpa only [List.append_assoc] using Forest.cons (.select q free c fit.1 fit.2.1 fit.2.2 left right) (.select (i:=id) leftO rightO) rest,emitted.transport ?_,?_,?_,?_⟩
      · simp only [reportColumns,List.map_cons,List.sum_cons,List.map_append,List.sum_append,Refine.columns,zero_add]
        ac_rfl
      · intro out rows
        apply rows.transport
        simp only [closedBands,List.map_cons,List.sum_cons,List.map_append,List.sum_append]
        ac_rfl
      · simp only [decisions,List.map_cons,List.sum_cons,List.length_cons,List.length_append]
        omega
      intro n total pay
      refine pay.push (.selected j.a.point.1 j.d.point.1 (j.state.rows.get i free.real.2) c) cur.1 cur.2 ?_ ?_
      · simp only [reportEvents,List.map_cons,List.sum_cons,←Multiset.coe_add,←Multiset.cons_coe,
          ←Multiset.singleton_add]
        ac_rfl
      simp only [measured];omega

theorem resume_inverted {job : BandJob} {y z : SiteData} {e f : EdgeEquality S T H}
    (free : q.colors.Uncolored (i+1))
    (hit : Discovered W j.a.point.1 (j.state.rows.get i free.real.2).p.1 j.d.point.1 e f)
    {a b : Event} (first : a.query.z.denomNeZero τ ∧ a.query.z.evalX τ = e.point.1)
    (second : b.query.z.denomNeZero τ ∧ b.query.z.evalX τ = f.point.1)
    (cur : start ∈ ClippedChain T ∅ ∧ start.1 ≤ (j.state.rows.get i free.real.2).p.1) (proof : Seal τ e f job) :
    Resume τ events (b::a::events) W (j::js) (cutWest j e i free.real.2 y :: cutEast j f i free.real.2 z :: js)
      (432 + classifyFee T H start (j.state.rows.get i free.real.2).p +
        Contact.cost e f (j.state.rows.get i free.real.2).p) done done (.invert job) := by
  rintro os ys later reports emitted
  cases reports with
  | cons left leftO tail =>
    cases tail with
    | cons right rightO rest =>
      refine ⟨(_,_)::_,by simpa only [List.append_assoc] using Forest.cons (.invert q free e f hit left right) (.invert proof leftO rightO) rest,emitted.pair first second ?_,?_,?_,?_⟩
      · simp only [reportColumns,List.map_cons,List.sum_cons,List.map_append,List.sum_append,Refine.columns]
        ac_rfl
      · intro out rows
        apply rows.transport
        simp only [closedBands,List.map_cons,List.sum_cons,List.map_append,List.sum_append ,normals,zero_add]
        ac_rfl
      · simp only [decisions,List.map_cons,List.sum_cons,List.length_append,List.length_cons]
        omega
      intro n total pay
      refine pay.push (.inverted j.a.point.1 j.d.point.1 (j.state.rows.get i free.real.2) e f) cur.1 cur.2 ?_ ?_
      · simp only [reportEvents,List.map_cons,List.sum_cons,←Multiset.coe_add,←Multiset.cons_coe,
          ←Multiset.singleton_add]
        ac_rfl
      simp only [measured];omega

theorem resume_pause {pp : Word} {stop : PayloadPause q} {z : SiteData}
    (park : Parked x sd τ s t j w z stop)
    (cert : CellTrace W j.a j.d j.state [.normal j.a j.d stop.saved] []) :
    Resume τ events events W (j::js) js 68 done (z::done) (.pause z pp) := by
  intro os ys later reports emitted
  obtain ⟨_,_,_,lo,hi,_,points,_,owner,_⟩ := park
  refine ⟨(_,[])::ys,Forest.cons cert (.pause ⟨lo,hi,points,owner⟩) reports,emitted.transport (by simp [reportColumns]),?_,
    by simp [decisions];omega,fun _ _ pay => pay.pause (by simp [reportEvents])⟩
  intro out rows
  exact rows.pause (v:=.normal j.a j.d stop.saved) ⟨lo,hi,points,owner⟩ (by simp [closedBands,normals])


end DCH.Unified.Merger.PhysMergerFinal.Start.Decode
