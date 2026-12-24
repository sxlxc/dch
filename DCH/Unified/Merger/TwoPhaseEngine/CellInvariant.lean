module
public import DCH.Unified.Merger.TwoPhaseEngine.CellFork
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp Overlay MergerBands CertRefine ColumnRay
open scoped Classical


namespace Refine
open Archive
open SplitterFast (fastSplitter)
variable {S T U : Finset Point} {H : Finset Shortcut} {W : EdgeWindows S U}
  {x : Data} {sd : Bool} {τ : Params} {s t u : State} {g : Heap} {w : Word}
  {n k limit : ℕ}

/-- The final parameter is the remaining allowance for the two ray paths.
The context includes every pending sibling and the accumulated output. -/
abbrev Context (S T : Finset Point) (H : Finset Shortcut) :=
  State → List (Job S T H) → List SiteData → ℕ → Prop

def footprint (jobs : List (Job S T H)) (done : List SiteData) :=
  ((jobs.map Job.z ++ done).flatMap SiteData.ids)

def stackHead (done : List SiteData) (bottom : Word) :=
  match bottom with
  | .nil => front (done.map SiteData.addr)
  | _ => (done.head?.map fun z : SiteData => Word.ptr z.addr).getD bottom

theorem stackHead_cons (z : SiteData) (done : List SiteData) (bottom : Word) :
    stackHead (z::done) bottom = .ptr z.addr := by cases bottom <;> rfl

def StackRows (h : Heap) (done : List SiteData) (bottom : Word := .nil) : Prop :=
  match done with
  | [] => True
  | z::zs => (∃ p, h.lookup z.addr = some (siteRow z p (stackHead zs bottom))) ∧
      StackRows h zs bottom

def Layout (base : Heap) (s : State) (jobs : List (Job S T H)) (done : List SiteData) (bottom : Word := .nil) :=
  (∃ out, Split s.heap out base ∧ out.keys = (footprint jobs done).toFinset) ∧
  (footprint jobs done).Nodup ∧ (∀ z ∈ done, Clean s.heap z) ∧
  Worklist s.heap (jobs.map Job.z) ∧ s.reg (port 0) = front ((jobs.map Job.z).map SiteData.addr) ∧
  saved s (arg 9) = .nil ∧ saved s (arg 3) = stackHead done bottom ∧ StackRows s.heap done bottom

/-- Only local obligations. A split must supply paths for the actual pivot.
The rays from side `sd` land on the opposite lane `!sd`. -/
structure Maintains (x : Data) (sd : Bool) (τ : Params) (base : Heap)
    (limit : ℕ) (P : Context S T H) : Prop where
  layout : ∀ {s js done fuel}, P s js done fuel → Layout base s js done ∧ s.size ≤ limit
  ready : ∀ {s j js done fuel}, P s (j::js) done fuel →
    j.cap s ≤ limit ∧
    Nonempty (PayloadQuery j.state j.a j.d) ∧ ∃ w g n, Source x sd τ s j w g n
  pause : ∀ {s j js done fuel w g n t k y} {q : PayloadQuery j.state j.a j.d}
    {stop : PayloadPause q}, P s (j::js) done fuel → Source x sd τ s j w g n →
    popProbe.Runs s t (k+64) (j.cap s) → Parked x sd τ (Phase.ready s w) t j w y stop →
    P t js (y::done) fuel
  route : ∀ {s j js done fuel w g n t k i l r c} {q : PayloadQuery j.state j.a j.d},
    P s (j::js) done fuel → Source x sd τ s j w g n →
    popProbe.Runs s t (k+64) (j.cap s) → Fork s t j w g n i l r →
    ∀ free : q.colors.Uncolored (i+1), Fits j c i free.real.2 →
      ∃ m ≤ fuel, ∃ left right, Aim x (!sd) τ c t.heap l r m left right ∧
      ∀ (v : State) (a b : Scratch), v.reg = t.reg →
        rays.Runs (packed t a) (packed v b) (3+rayCost m) t.size →
        Landed x (!sd) τ c t.heap l r v.heap → Guarded x (!sd) τ c l r v.heap →
        v.heap.lookup l.line.addr = some (lineRow left) →
        v.heap.lookup r.line.addr = some (lineRow right) →
        ∃ y z : SiteData, Written v.heap l true y ∧ Written v.heap r false z ∧
        y.hi.matches τ true (.selected c) ∧ z.lo.matches τ false (.selected c) ∧
        siteReserve y = siteReserve l.site ∧ siteReserve z = siteReserve r.site ∧
        ∀ a, swapTop.Runs v a 9 v.size → a.reg (port 0) = .ptr r.site.addr →
        saved a = saved v → field a.heap r.site.addr 9 = .ptr l.site.addr →
        field a.heap l.site.addr 9 = r.work →
        P a (eastJob j c i free.real.2 z :: westJob j c i free.real.2 y :: js) done (fuel-m)

def Positive (U : Finset Point) (js : List (Job S T H)) :=
  ∀ j ∈ js, RoofSite S T U H j.a.point.1 j.d.point.1 ∧ Above U j

structure Stable (_W : EdgeWindows S U) (x : Data) (sd : Bool) (τ : Params) (base : Heap)
    (limit : ℕ) (P : Context S T H) : Prop extends Maintains x sd τ base limit P where
  strict : ∀ {s js done fuel}, P s js done fuel → Positive U js

def Matches (τ : Params) : StoredBand S T H → SiteData → Prop
  | .normal a d u, z => z.lo.matches τ false a ∧ z.hi.matches τ true d ∧
    z.inner.map (Loc.eval τ) = u.rows.items.map SiteInput.p ∧ z.owner = none ∧
    ∀ V K, Stamp.Guards τ S V K z
  | .inverted _ _, _ => False

/-- The groups are in geometric order. The worklist visits the eastern group first. -/
inductive Forest (W : EdgeWindows S U) (τ : Params) :
    List (Job S T H) → List SiteData → List (PhaseEvent S T H) → Prop
  | nil : Forest W τ [] [] []
  | cons {j : Job S T H} {js ys zs F es rest}
      (valid : j.a.Ordered j.d ∧ RoofSite S T U H j.a.point.1 j.d.point.1 ∧ Above U j)
      (trace : CellTrace W j.a j.d j.state F es) (rows : List.Forall₂ (Matches τ) F ys)
      (tail : Forest W τ js zs rest) : Forest W τ (j::js) (zs ++ ys) (rest ++ es)

end Refine

end DCH.Unified.Merger.TwoPhaseEngine
