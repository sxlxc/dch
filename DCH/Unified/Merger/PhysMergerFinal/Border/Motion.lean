module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Span
public import DCH.Unified.Merger.TwoPhaseEngine.CursorWalkHardware
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Border
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion Refine Start.Decode
open GuardWindowBridge Schedule
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {W : EdgeWindows S (discretize T H)}
  {p q : SiteEnd S T H} {s : PayloadState S} {j : Refine.Job S T H} {tab : CandidateTable S}
  {os out : List Op} {rs : List (Report S T H)} {bs : List (StoredBand S T H)}
  {es : List (PhaseEvent S T H)} {zs : List SiteData} {events : List Event}


open Start
open MergerCharges CertRefine
variable {x : Data} {sd : Bool} {h base : Heap} {loc : Point → Loc}
  {v t : State} {m B limit k : ℕ} {a b : Contact.Bank} {z : Forward.Aux} {r : Forward.Scratch}

open SplitterFast (fastSplitter)
open FingerTree24Mut (Step)
open Forward (columns)
variable {lo hi : Loc} {g : Heap} {z₀ : SiteData}
  {l d : BoundRec} {vs : List Loc} {handle : Word} {phi : ℕ}


open TwoPhaseEngine.Cursor (Marked Walk along Model Physical)
open Set
variable {u w : Loc} {n : ℕ}
local notation "outer" => UpperChain (discretize T H)
local notation "count" => DCH.Merger.closedColumns

open TwoPhaseEngine.Cursor (march march_runs)
open RegisterMap (gather store)
def arrows : Fin 6 ↪ Fin R_tp where
  toFun := ![port 1,slot (arg 2),slot (arg 3),port 2,port 3,port 4]
  inj' := by intro i j;fin_cases i <;> fin_cases j <;>
    first | decide | (intro; rfl) | (intro h; exfalso; revert h; apply slots_ne; decide)

def stretch (n : ℕ) : Machine :=
  RegisterMap.program (.seq 5 (march false n) (march true n)) arrows

theorem stretch_runs (ports : Ports v l d u w handle) (left : Walk v.heap false n u lo)
    (right : Walk v.heap true n w hi) :
    ∃ t, (stretch n).Runs v t (17*n+1+17*n) v.size ∧ t.heap = v.heap ∧
      Ports t l d lo hi handle := by
  let c := gather arrows v
  obtain ⟨o,west,mem,atW,keep⟩ := march_runs (s:=c) (east:=false) ports.west left rfl
  have next : o.reg 2 = .ptr w.addr := (keep 2 (by decide) (by decide)).trans ports.east
  obtain ⟨last,east,eq,atE,safe⟩ := march_runs (s:=o) (east:=true) next right mem
  have call := RegisterMap.runs _ arrows v.reg
    ((Routine.seq_runs 5 west east).mono le_rfl (max_le le_rfl west.output_size))
  unfold c at call
  rw [RegisterMap.store_gather] at call
  let t := store arrows v.reg last
  have out (i : Fin R_tp) (m : ∀ k, arrows k ≠ i) : t.reg i = v.reg i :=
    RegisterMap.outside _ _ _ m
  have at_ (i) : t.reg (arrows i) = last.reg i := RegisterMap.inside ..
  refine ⟨t,call,eq.trans mem,?_,?_,?_,?_,?_,?_⟩
  · exact (out (slot (arg 0)) (by intro k;fin_cases k <;> first | decide | (apply slots_ne;decide))).trans ports.left
  · exact (out (slot (arg 1)) (by intro k;fin_cases k <;> first | decide | (apply slots_ne;decide))).trans ports.right
  · exact (at_ 1).trans ((safe 1 (by decide) (by decide)).trans atW)
  · exact (at_ 2).trans atE
  · exact (out (slot (arg 4)) (by intro k;fin_cases k <;> first | decide | (apply slots_ne;decide))).trans ports.empty
  exact (out (port 0) (by intro k;fin_cases k <;> decide)).trans ports.tree

structure Distance (τ : Params) (j : Refine.Job S T H) (u w : Loc) (n : ℕ) : Prop where
  westRange : ∃ v ∈ UpperChain T, v.1 ≤ j.a.point.1
  eastRange : ∃ v ∈ UpperChain T, j.d.point.1 ≤ v.1
  left : count outer j.a.point.1 (u.eval τ).1 < n
  right : count outer (w.eval τ).1 j.d.point.1 < n

structure Route (x : Data) (sd : Bool) (h : Heap) (n : ℕ) (u w lo hi : Loc) : Prop where
  left : Walk h false n u lo
  right : Walk h true n w hi
  start : u ∈ x.lane (!sd)
  finish : w ∈ x.lane (!sd)
  l : lo ∈ x.lane (!sd)
  r : hi ∈ x.lane (!sd)
  certified : ∀ᶠ τ in levels, ∀ {T H}, Model x (!sd) τ T H →
    Marked false T H n (u.eval τ) (lo.eval τ) ∧ Marked true T H n (w.eval τ) (hi.eval τ)

theorem find_route (physical : Physical x h (!sd)) (mu : u ∈ x.lane (!sd))
    (mw : w ∈ x.lane (!sd)) (start : ¬scalarTag h u.addr) (finish : ¬scalarTag h w.addr)
    (n : ℕ) : ∃ lo hi, Route x sd h n u w lo hi := by
  obtain ⟨lo,ml,l,cert⟩ := physical.walk false n mu start
  obtain ⟨hi,mh,r,cert'⟩ := physical.walk true n mw finish
  refine ⟨_,_,l,r,mu,mw,ml,mh,?_⟩
  filter_upwards [cert,cert'] with τ a b
  exact fun {_ _} m => ⟨a m,b m⟩

theorem Route.span (route : Route x sd h n u w lo hi) (pos : 0 < n) :
    ∀ᶠ τ in levels, ∀ {S T : Finset Point} {H : Finset Shortcut}, ∀ (_ : Model x (!sd) τ T H)
      (_ : Ribbon.Surface x (!sd) h τ T H)
      (_ : Forward.Unique (x.lane (!sd))) (j : Refine.Job S T H),
      Distance τ j u w n → Reach x sd τ j lo hi ∧
        (columns (x.lane (!sd)) τ lo hi).length ≤ 3*n+3*n+(2*count (UpperChain (discretize T H)) (u.eval τ).1 (w.eval τ).1+4) := by
  filter_upwards [route.certified] with τ cert
  intro S T H model surf inj j dist
  obtain ⟨l,r,lim⟩ := spanned surf inj route.start route.finish
    route.l route.r route.left route.right pos
  obtain ⟨a,b⟩ := cert model
  exact ⟨⟨route.l,route.r,l,r,west a dist.westRange dist.left,east b dist.eastRange dist.right⟩,lim⟩

end DCH.Unified.Merger.PhysMergerFinal.Border
