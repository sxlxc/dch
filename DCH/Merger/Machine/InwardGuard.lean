module

public import DCH.Merger.ExposedPatch
public import DCH.Merger.Machine.Incidence
import Mathlib.Tactic

/-! An inward guard lies on the true incident source edge. Initialize an
edge's pointer to the first equality in the corresponding direction by
the same native incidence sweep used at creation. This lookup never walks
vertices of a locally inner hull. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.InwardGuard
open Set Overlay GuardIndex Historical Incidence PointerMachine FingerTree.Code FingerTree.Code.Flow
open scoped Classical
variable {S V : Finset Point} {G : Finset Shortcut}
local notation "E" => EdgeEquality S V G
local notation "C" => PointCertificate S V G

def cells (d : Bool) (address : E → ℕ) (es : List E) : List Incidence.Cell :=
  es.map (fun e => (address e,key d e.point.1))

private theorem first_strict (prev : Word) (x : ℝ) (vs : List Incidence.Cell) (a : ℕ) (y : ℝ)
    (sorted : vs.Pairwise (fun v w => v.2≤w.2)) (present : (a,y)∈vs) (after : x<y)
    (minimum : ∀ c∈vs, x<c.2 → y≤c.2) (unique : ∀ c∈vs, c.2=y → c.1=a) :
    (bracket prev x vs).2 = .ptr a := by
  induction vs generalizing prev with
  | nil => simp at present
  | cons v vs ih =>
    by_cases lt : x<v.2
    · have le := minimum v List.mem_cons_self lt
      have ge : v.2≤y := (List.mem_cons.mp present).elim (fun h => h ▸ le_rfl) (fun h => (List.pairwise_cons.mp sorted).1 _ h)
      simp [bracket,lt,unique v List.mem_cons_self (ge.antisymm le)]
    · have hmem := (List.mem_cons.mp present).resolve_left (fun eq => lt (eq ▸ after))
      simpa [bracket,lt] using ih (.ptr v.1) (List.pairwise_cons.mp sorted).2 hmem
        (fun c h => minimum c (List.mem_cons_of_mem _ h)) (fun c h => unique c (List.mem_cons_of_mem _ h))

private theorem key_flip (d : Bool) (x : ℝ) : key (!d) x = -(key d x) := by cases d <;> simp [key]

theorem aligned {d : Bool} {Q : Finset C} {X : Finset E} {x : ℝ} {e : E}
    (inward : Nearest (!d) Q X (.equality e) x) (strict : key d x<key d e.point.1)
    (address : E → ℕ) (es : List E) (complete : ∀ f, f∈es ↔ f∈X)
    (sorted : (cells d address es).Pairwise (fun v w => v.2≤w.2)) :
    (bracket .nil (key d x) (cells d address es)).2=.ptr (address e) := by
  have hit : e∈X := by simpa [ends] using inward.1
  apply first_strict _ _ _ _ (key d e.point.1) sorted (List.mem_map_of_mem ((complete e).mpr hit)) strict
  · intro c m after
    obtain ⟨f,mem,rfl⟩ := List.mem_map.mp m
    have here : SiteEnd.equality f∈ends Q X := Finset.mem_union_right _ (Finset.mem_image_of_mem _ ((complete f).mp mem))
    have elig : key (!d) (face (!d) (.equality f)).1≤key (!d) x := by
      rw [equality_face,key_flip,key_flip]
      exact neg_le_neg after.le
    have order := inward.2.2 _ here elig
    rw [equality_face,equality_face,key_flip,key_flip] at order
    exact neg_le_neg_iff.mp order
  · intro c m same
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp m
    have eq := SiteEnd.column_injective (a₁:=SiteEnd.equality f) (a₂:=SiteEnd.equality e) (key_inj d same)
    exact congrArg address (SiteEnd.equality.inj eq)

/-- The same sorted scan initializes all the incidence bits. Its output uses
the actual stable addresses of the inward equality, in either direction. -/
theorem install (d : Bool) (address : E → ℕ) (es : List E) (guards : List Incidence.Cell) (m : Memory)
    (X : Finset E) (complete : ∀ f, f∈es ↔ f∈X)
    (ordered : guards.Pairwise (fun a b => a.2≤b.2))
    (sorted : (cells d address es).Pairwise (fun a b => a.2≤b.2)) (distinct : (guards.map Prod.fst).Nodup)
    (grows : Incidence.Stream m.heap guards) (erows : Incidence.Stream m.heap (cells d address es))
    (gcur : m.regs 0=Incidence.head guards) (ecur : m.regs 1=Incidence.head (cells d address es))
    (prev : m.regs 2=.nil) (null : m.regs 3=.nil) :
    ∃ n : Memory, ∃ c : (machine Incidence.blocks).Call (Incidence.At 0 m) (Incidence.At 5 n),
      c.time ≤ 9*(guards.length+es.length)+1 ∧ c.space≤m.heap.keys.card ∧ n.heap.keys=m.heap.keys ∧
      Incidence.Frame m.heap n.heap guards ∧ ∀ (q : Finset C) (e : E) (g : ℕ) (x : ℝ), (g,key d x)∈guards →
        Nearest (!d) q X (.equality e) x → key d x<key d e.point.1 →
        FingerTree.Code.read n.heap g 3=some (.ptr (address e)) := by
  obtain ⟨n,c,t,s,keys,frame,writes⟩ := initialize_links guards (cells d address es) m distinct grows erows gcur ecur prev null ordered
  refine ⟨n,c,by simpa [cells] using t,s,keys,frame,?_⟩
  intro q e g x here near strict
  exact (writes _ here).2.trans (congrArg some (aligned near strict address es complete sorted))

end DCH.Merger.Physical.InwardGuard
