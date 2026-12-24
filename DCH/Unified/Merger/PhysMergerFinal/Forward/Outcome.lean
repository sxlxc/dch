module
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Route
import Mathlib.Tactic

/-! Only charge for the splitter and contact phases in the normal and
inverted cases. The indexed probe is paid by the two finger spans. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Forward
open TwoPhaseEngine TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical
open Contact (Bank)
open GuardWindowBridge Schedule

inductive Outcome (x : Data) (sd : Bool) (τ : Params) (base h : Heap)
    (s : State) (j : Job S T H) (js : List (Job S T H)) (done : List SiteData)
    (w : Word) (g : Heap) (n : ℕ) (q : PayloadQuery j.state j.a j.d)
    (W : EdgeWindows S (discretize T H)) (loc : Point → Loc) (events : List Event) (bottom : Word) :
    Contact.Bank → Triple → ℕ → ℕ → List (Job S T H) → List SiteData → List Event → Prop
  | paused {a z} {scratch extra : Contact.Bank} (stop : PayloadPause q)
      (park : Parked x sd τ (Phase.ready s w) a j w z stop)
      (layout : Layout base a js (z::done) bottom)
      (cert : CellTrace W j.a j.d j.state [.normal j.a j.d stop.saved] []) :
      Outcome x sd τ base h s j js done w g n q W loc events bottom extra
        ((Banks.store a.reg scratch a.heap).extend extra) (reserve js (z::done)) 68 js (z::done) events
  | selected {a i c z y} {scratch extra : Contact.Bank} (free : q.colors.Uncolored (i+1)) (fit : Fits j c i free.real.2)
      (layout : Layout base a
        (eastJob j c i free.real.2 z :: westJob j c i free.real.2 y :: js) done bottom)
      (effect : NormalEffect x sd τ h s a j js w g n i y z loc c)
      (fixed : Fixed s a)
      (named : Access.Here (x.lane sd) y.hi ∧ Access.Here (x.lane sd) z.lo)
      (hi : y.hi.matches τ true (.selected c)) (lo : z.lo.matches τ false (.selected c))
      (drop : 1 + probeBudget S j.a.point.1 c.origin.1 +
        probeBudget S c.origin.1 j.d.point.1 ≤ j.budget) :
      Outcome x sd τ base h s j js done w g n q W loc events bottom extra
        ((Banks.store a.reg scratch a.heap).extend extra)
        (reserve (eastJob j c i free.real.2 z :: westJob j c i free.real.2 y :: js) done)
        (87 + normalCost c)
        (eastJob j c i free.real.2 z :: westJob j c i free.real.2 y :: js) done events
  | inverted {t left right i l r extra u p d mid v a b y z w' g' end_} {e f : EdgeEquality S T H}
      (free : q.colors.Uncolored (i+1))
      (fork : Fork s t j w g n i l r)
      (hit : Discovered W j.a.point.1 (j.state.rows.get i free.real.2).p.1 j.d.point.1 e f)
      (hp : right.heap = flagged l r t.heap) (same : left.heap = right.heap)
      (west : Contact.Found x sd h τ false e left) (east : Contact.Found x sd h τ true f right)
      (cut : Deleted (stashHead (reload t right)) left right u l r p d τ
        (trimSlice .high e.point.1 (j.state.rows.left (i+1) free.real.2)).1
        (trimSlice .low f.point.1 (j.state.rows.right (i+1) free.real.2)).1)
      (first : Logged x sd h τ false e left u mid events a)
      (second : Logged x sd h τ true f right mid v (a::events) b)
      (eastWrite : Changes (d.cells false) v.heap g')
      (westWrite : Changes (p.cells true) g' y.heap)
      (westBound : Patched y.heap p true z τ e) (eastBound : Patched y.heap d false w' τ f)
      (live : CrossLives x sd z ∧ CrossLives x sd w')
      (keep : Seed.Contains base y.heap)
      (log : Contact.Log y.heap (b::a::events))
      (head : saved y (Emit.source 3) = headE (b::a::events))
      (inc : Seed.Contains u.heap v.heap)
      (fixed : ∀ i, StablePort i → saved y i = saved u i)
      (cur : end_.reg (port 0) = .ptr p.site.addr)
      (batch : Contact.Batch x sd h τ e f left right y end_ (b::a::events))
      (work : Worklist end_.heap (z.finish p.site true :: w'.finish d.site false :: js.map Job.z) ∧
        ∀ k ∈ (js.map Job.z ++ done).flatMap SiteData.ids, end_.heap.lookup k = s.heap.lookup k)
      (drop : 1 + probeBudget S j.a.point.1 e.point.1 +
        probeBudget S f.point.1 j.d.point.1 ≤ j.budget) :
      Outcome x sd τ base h s j js done w g n q W loc events bottom extra (held end_ left right)
        (archiveReserve [p.site,d.site] + reserve js done)
        (432 + Contact.cost e f (j.state.rows.get i free.real.2).p)
        (cutWest j e i free.real.2 (z.finish p.site true) ::
          cutEast j f i free.real.2 (w'.finish d.site false) :: js) done (b::a::events)


open FingerTree24Mut (Step)

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}


variable {a b : Loc} {east : Bool}

open FingerTree24Mut (Item Tree24Model)
variable {vs : List Loc} {xs : List Item} {o : Heap} {d : Span}

open Contact (Bank)
open GuardWindowBridge Schedule


variable {z : Aux} {u v : Triple} {k m limit : ℕ} {extra : Contact.Bank}

variable {bottom : Word} {W : EdgeWindows S (discretize T H)} {more : List (Job S T H)}
  {events : List Event} {out : Triple} {after_ cost : ℕ}
  {q : PayloadQuery j.state j.a j.d} {pending : List SiteData} {later : List Event} {input : Triple}

theorem Outcome.legacy (res : Outcome x sd τ base h s j js done w g n q W loc
    events bottom extra out after_ cost more pending later) (start : Point) :
    ∃ price, ScanOutcome x sd τ base h s j js done w g n q W loc start
      events bottom extra out after_ price more pending later := by
  cases res with
  | paused stop park layout cert => exact ⟨_,.paused stop park layout cert⟩
  | selected free fit lay effect fixed _ hi lo drop => exact ⟨_,.selected free fit lay effect fixed hi lo drop⟩
  | inverted free fork hit hp same west east cut first second wr wl pl pr _ keep log' hd inc fixed cur batch work drop =>
    exact ⟨_,.inverted free fork hit hp same west east cut first second wr wl pl pr keep log' hd inc fixed cur batch work drop⟩

def Matches (τ : Params) (vs : List Loc) (d : Span) (j : Job S T H) :=
  d.Holds τ vs j.a.point.1 j.d.point.1

def Support (τ : Params) (vs : List Loc) (d : Span) (move : Move)
    (js more : List (Job S T H)) :=
  ∃ new, more = new ++ js ∧ List.Forall₂ (Matches τ vs) (move.children d) new

def potential (ds : List Span) := (ds.map Span.pay).sum

def turnFee := 60 + detectFee + Span.perSplit

theorem Move.pay {inv : Bool} (lo : d.lo < m) (hi : m ≤ d.hi) :
    d.cost m + potential ((Move.split inv m).children d) ≤ d.pay + Span.perSplit := by
  have := Span.split lo hi
  cases inv <;> simp [potential,Move.children] <;> omega

end DCH.Unified.Merger.PhysMergerFinal.Start.Forward
