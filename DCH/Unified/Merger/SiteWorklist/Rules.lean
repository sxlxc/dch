module

public import DCH.Unified.Merger.SiteWorklist.Commit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

variable {base f : Rows 10} {x : Site} {c : ProtectedColoring x.inner.length}

theorem Ready.mono (r : Ready base x c) (inc : Seed.Contains base f) : Ready f x c := by
  obtain ⟨l,r,red,blue,⟨i,j,u,v,lp,rp,lk,rd,h,g⟩,geo⟩ := r
  refine ⟨l,r,red,blue,⟨i,j,u,v,lp,rp,inc _ _ lk,inc _ _ rd,h,g⟩,
    geo.left.mono inc,geo.right.mono inc,?_⟩
  intro k
  obtain ⟨a,p,eq,⟨w,read,data⟩,bits⟩ := geo.samples k
  exact ⟨a,p,eq,⟨w,inc _ _ read,data⟩,bits⟩

theorem Projection.Stored.mono {v : Projection} {w} (h : v.Stored base w)
    (inc : Seed.Contains base f) : v.Stored f w := by
  obtain ⟨i,r,e,lk,⟨u,read,pt⟩,a,b,d,g,line,z⟩ := h
  exact ⟨i,r,e,inc _ _ lk,⟨u,inc _ _ read,pt⟩,a,b,d,g,
    lineAt.mono (l:=some v.edge) line inc,z⟩

/-- Local invariant for the protected subdivision loop. The condition
ranges over all uncolored entries, independently of the machine's choice. -/
structure Rules (base : Rows 10) (valid : Site → Prop) : Prop where
  colors : ∀ x, valid x → ∀ a, x.Owns a →
    ∃ c, Compatible x a c ∧ Ready base x c
  hit : ∀ x, valid x → ∀ c, Ready base x c → ∀ i, c.Uncolored i →
    ∀ m : Item, x.inner[i-1]? = some (m.key,m.payload) →
    x.leftUsed.toNat < i ∧ i + x.rightUsed.toNat ≤ x.inner.length ∧ ∃ v : Projection, v.Stored base m.payload ∧
      ∀ s p q j, valid (childL x i v s p j) ∧ valid (childR x i v s q)

def eligible (x : Site) := x.inner.length - x.leftUsed.toNat - x.rightUsed.toNat
def rank (x : Site) := 2*eligible x+1
def fuel (xs : List Site) := (xs.map rank).sum

inductive Change (base : Rows 10) (x : Site) : List Site → List Site → Prop
  | pause {c : ProtectedColoring x.inner.length} {s : State} {z : ℕ}
      (ready : Ready base x c) (covered : ∀ i, ¬c.Uncolored i) :
      Change base x [] [paused x s z]
  | split {c : ProtectedColoring x.inner.length} {s : State} {i p q j : ℕ}
      {v : Projection} {m : Item} (ready : Ready base x c)
      (hit : c.Uncolored i) (idx : x.inner[i-1]? = some (m.key,m.payload))
      (lo : x.leftUsed.toNat < i) (hi : i + x.rightUsed.toNat ≤ x.inner.length) (stored : v.Stored base m.payload) :
      Change base x [childL x i v s p j,childR x i v s q] []

theorem Change.progress {kids bands : List Site} (h : Change base x kids bands) :
    fuel kids < rank x ∧ mass kids + mass bands ≤ weight x + 2 ∧
      (∀ y ∈ bands, y.cell.closed = true) := by
  cases h <;> simp [fuel,rank,eligible,childL,childR,mass,weight,paused]
  omega

theorem Context.of_loaded {s : State} {x} (h : Loaded s x) (n : s.reg 33 = .nil) :
    Context s x := ⟨h.next,n,h.left,h.right,h.head,h.tail,h.polarity⟩

def commit := branch 29 33 (embed (publish.toRoutine 33))
  (seq project (embed (forkStep.toRoutine 33)))

def protectedStepRoutine := seq (embed (pop.toRoutine 33)) (seq query commit)
def localFee (x : Site) := price x + projectCost + 80

structure Result (base : Rows 10) (valid : Site → Prop) (x : Site)
    (xs ys : List Site) (t : Memory) (z : ℕ) : Prop where
  step : ∃ kids bands, Change base x kids bands ∧
    (∀ k ∈ kids, valid k) ∧ reserve kids + reserve bands = z ∧
    Stacks base (view t) (kids++xs) (bands++ys)

end DCH.Unified.Merger.SiteWorklist
