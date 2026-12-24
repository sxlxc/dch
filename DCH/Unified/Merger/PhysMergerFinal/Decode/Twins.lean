module
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Resume
import Mathlib.Tactic

/-! Two reflected boundaries remain accessible for each new reverse job. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Decode
open TwoPhaseEngine TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}

open Contact (Bank)

open Fusion Contact

def boundaryIds (z : BoundRec) := z.addr :: (z.line.map Line.addr).toList

def FullLine (x : Data) (sd : Bool) (l : Line) :=
  l.a ∈ x.lane sd ∧ l.b ∈ x.lane sd ∧ l.hitA = none ∧ l.hitB = none ∧ l.route = none

def Anchor (x : Data) (sd : Bool) (f : Heap) (east : Bool) (z : BoundRec) :=
  z.vertex ∈ x.lane (!sd) ∧ f.lookup z.addr = some (boundRow z) ∧
    ∀ l ∈ z.line, f.lookup l.addr = some (lineRow l) ∧ (if east then l.b else l.a) ∈ x.lane sd ∧ FullLine x sd l

def Op.aux : Op → List ℕ
  | .invert j => j.addr :: (boundaryIds j.lo ++ boundaryIds j.hi)
  | _ => []

def Op.live (x : Data) (sd : Bool) (f : Heap) : Op → Prop
  | .invert j => Anchor x sd f false j.lo ∧ Anchor x sd f true j.hi
  | _ => True

def TwinRows (x : Data) (sd : Bool) (f : Heap) (os : List Op) (batch : List ℕ) :=
  os.flatMap Op.aux = batch ∧ ∀ o ∈ os, Op.live x sd f o

variable {o : Op} {z : BoundRec} {east : Bool} {f : Heap} {os : List Op} {batch : List ℕ}

theorem Anchor.move (a : Anchor x sd f east z)
    (keep : ∀ i ∈ boundaryIds z, g.lookup i = f.lookup i) :
    Anchor x sd g east z := by
  refine ⟨a.1,(keep _ List.mem_cons_self).trans a.2.1,?_⟩
  intro line m
  change z.line = some line at m
  exact ⟨(keep _ (by simp [boundaryIds,m])).trans (a.2.2 _ m).1,(a.2.2 _ m).2⟩

theorem Op.live_move (a : Op.live x sd f o)
    (keep : ∀ i ∈ o.aux, g.lookup i = f.lookup i) :
    Op.live x sd g o := by
  cases o with
  | pause | select => trivial
  | invert job =>
    exact ⟨a.1.move (fun _ m => keep _ (.tail _ (List.mem_append_left _ m))),
      a.2.move (fun _ m => keep _ (.tail _ (List.mem_append_right _ m)))⟩

theorem TwinRows.move (a : TwinRows x sd f os batch)
    (keep : ∀ i ∈ batch, g.lookup i = f.lookup i) :
    TwinRows x sd g os batch := by
  refine ⟨a.1,fun o m => Op.live_move (a.2 o m) ?_⟩
  intro i mi
  apply keep
  rw [←a.1]
  exact List.mem_flatMap.mpr ⟨_,m,mi⟩

theorem live_mirror {q : Exact.Query} {u : State} {e : EdgeEquality S T H}
    (one : Result h east τ (x.lane sd) (x.lane (!sd)) T e u q)
    {i j : ℕ} (lo : z = descriptor east q i j)
    (line : f.lookup i = some (lineRow (reflected q i)))
    (bound : f.lookup j = some (boundRow z)) : Anchor x sd f east z := by
  subst z
  refine ⟨?_,bound,?_⟩
  · cases east
    · exact one.second.2
    exact one.second.1
  intro l ml
  obtain rfl := Option.some.inj (show some (reflected q i) = some l from ml)
  refine ⟨line,?_,one.first.1,one.first.2,rfl,rfl,rfl⟩
  cases east
  · exact one.first.1
  exact one.first.2

theorem housed {q r : Exact.Query} {a b : State} {e d : EdgeEquality S T H}
    {job : BandJob} (push : Contact.Pushed s t q r job g)
    (one : Result h false τ (x.lane sd) (x.lane (!sd)) T e a q)
    (two : Result h true τ (x.lane sd) (x.lane (!sd)) T d b r)
    {k n i j : ℕ}
    (fn : n ∉ s.heap.insert k (lineRow (reflected r k)))
    (fi : i ∉ (s.heap.insert k (lineRow (reflected r k))).insert n (boundRow job.hi))
    (fj : j ∉ ((s.heap.insert k (lineRow (reflected r k))).insert n (boundRow job.hi)).insert
      i (lineRow (reflected q i)))
    (hi : job.hi = descriptor true r k n) (lo : job.lo = descriptor false q i j)
    (eq : g = (((s.heap.insert k (lineRow (reflected r k))).insert n (boundRow job.hi)).insert
      i (lineRow (reflected q i))).insert j (boundRow job.lo)) :
    (Op.invert job).aux = [job.addr,j,i,n,k] ∧ Op.live x sd t.heap (.invert job) := by
  have p : Seed.Contains g t.heap := by rw [push.heap];exact Divide.include_insert push.fresh _
  have a := Divide.include_insert fn (boundRow job.hi)
  have b := Divide.include_insert fi (lineRow (reflected q i))
  have c := Divide.include_insert fj (boundRow job.lo)
  rw [eq] at p
  refine ⟨by rw [Op.aux,hi,lo];rfl,live_mirror one lo ?_ ?_,live_mirror two hi ?_ ?_⟩
  · exact p _ _ (c _ _ (Finmap.lookup_insert _))
  · exact p _ _ (Finmap.lookup_insert _)
  · exact p _ _ (c _ _ (b _ _ (a _ _ (Finmap.lookup_insert _))))
  exact p _ _ (c _ _ (b _ _ (Finmap.lookup_insert _)))

end DCH.Unified.Merger.PhysMergerFinal.Start.Decode
