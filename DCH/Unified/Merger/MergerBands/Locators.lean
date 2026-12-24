module

public import DCH.Unified.Merger.MergerBands.Update
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerBands
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Update

def address (I : Inputs) (loc : LocatorTable) (xs : List Cell) (q : Point) :=
  if q ∈ I.visible then loc.locate q else (table xs).locate q

/-- The locator table is a logical view of persistent shells. Only the
reported cells contribute new addresses. -/
def nextTable (I J : Inputs) (loc : LocatorTable) (xs : List Cell) : LocatorTable where
  locate := address I loc xs
  deref i := if h : ∃ q ∈ J.visible, address I loc xs q = i then some h.choose else none

variable {I J : Inputs} {loc : LocatorTable} {xs : List Cell}
  {d : Directory} {h : Rows 10} {f : Fin 10}

theorem stable (I J : Inputs) (loc : LocatorTable) (xs : List Cell) :
    ∀ q ∈ I.visible, q ∈ J.visible → (nextTable I J loc xs).locate q = loc.locate q := by
  intro q m _
  simp [nextTable,address,m]

theorem names (loc : LocatorTable) (order : xs.map Cell.point = I.report J) :
    ∀ x ∈ xs, x.addr = (nextTable I J loc xs).locate x.point := by
  intro x m
  have fresh : x.point ∉ I.visible := by
    have hit : x.point ∈ I.report J := order ▸ List.mem_map_of_mem m
    exact of_decide_eq_true (List.mem_filter.mp hit).2
  have nd : (xs.map Cell.point).Nodup := by
    rw [order,Inputs.report]; exact (Tie.Book.nodup J).filter _
  have e : ∃ y ∈ xs, y.point = x.point := ⟨x,m,rfl⟩
  simp only [nextTable,address,ite_eq_right fresh,table,dite_eq_left e]
  rw [List.inj_on_of_nodup_map nd e.choose_spec.1 m e.choose_spec.2]

theorem read_report (src : Copy.Source h (.report f) xs) :
    ∀ x ∈ xs, ∃ r, h.lookup x.addr = some r ∧ r 0 = .ptr x.base := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨⟨r,l,p,_⟩,_,tail⟩ := src
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨r,l,p⟩
    exact ih tail x m

def Shells (d : Directory) (h : Rows 10) (loc : LocatorTable) (J : Inputs) :=
  ∀ q ∈ J.visible, ∃ r, h.lookup (loc.locate q) = some r ∧ r 0 = .ptr (d.base q)

theorem next_shells (src : Copy.Source h (.report f) xs) (based : Based d xs)
    (order : xs.map Cell.point = I.report J)
    (survive : ∀ q ∈ I.visible, q ∈ J.visible →
      ∃ r, h.lookup (loc.locate q) = some r ∧ r 0 = .ptr (d.base q)) :
    Shells d h (nextTable I J loc xs) J := by
  intro q m
  by_cases old : q ∈ I.visible
  · rw [stable I J loc xs _ old m]
    exact survive q old m
  have report : q ∈ I.report J := List.mem_filter.mpr ⟨m,decide_eq_true old⟩
  rw [← order,List.mem_map] at report
  obtain ⟨x,mx,rfl⟩ := report
  rw [← names loc order x mx,← based x mx]
  exact read_report src x mx

theorem valid_next (inj : Set.InjOn d.base (↑J.points : Set Point))
    (shells : Shells d h (nextTable I J loc xs) J) : (nextTable I J loc xs).Valid J := by
  intro q m
  have eq : ∃ p ∈ J.visible, address I loc xs p = address I loc xs q := ⟨q,m,rfl⟩
  simp only [nextTable,dite_eq_left eq,Option.some.injEq]
  obtain ⟨p,same⟩ := eq.choose_spec
  obtain ⟨r,l,x⟩ := shells _ p
  obtain ⟨u,k,y⟩ := shells _ m
  change (nextTable I J loc xs).locate _ = (nextTable I J loc xs).locate _ at same
  rw [same] at l
  obtain rfl := Option.some.inj (l.symm.trans k)
  exact inj (Tie.visible_point p) (Tie.visible_point m) (Word.ptr.inj (x.symm.trans y))

end Update
end DCH.Unified.Merger.MergerBands
