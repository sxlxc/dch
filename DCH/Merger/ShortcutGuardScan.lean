module

public import DCH.Merger.ApplyShortcutCursor
public import DCH.Merger.MarkerScan
import Mathlib.Tactic

/-! Scan disjoint stored shortcut extents and sorted geometric columns.
The output consists of exactly the extents hit by a column and exactly
the columns lying outside every extent. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.ShortcutGuardScan
open Set Overlay MarkerGap
open scoped Classical

def CutHits (g : CutGuard) (p : Point) := p.1∈Icc g.lo g.hi
abbrev Ordered (G : List CutGuard) := G.Pairwise (fun g h => g.hi<h.lo)
abbrev Increasing (P : List Point) := P.Pairwise (fun p q => p.1≤q.1)

structure Result where
  hit : List CutGuard
  free : List Point
  cost : ℕ

def scan : List CutGuard → List Point → Result
  | [],P => ⟨[],P,1⟩
  | g::G,P =>
    let pre := readWhile (fun p : Point => decide (p.1<g.lo)) P
    let mid := readWhile (fun p : Point => decide (p.1≤g.hi)) pre.rest
    let next := scan G mid.rest
    ⟨if mid.taken.isEmpty then next.hit else g::next.hit, pre.taken++next.free,
      pre.visits+mid.visits+pre.taken.length+next.cost+1⟩

theorem cost (G : List CutGuard) (P : List Point) : (scan G P).cost≤2*P.length+3*G.length+1 := by
  induction G generalizing P with
  | nil => simp [scan]
  | cons g G ih =>
    let l := readWhile (fun p : Point => decide (p.1<g.lo)) P
    let m := readWhile (fun p : Point => decide (p.1≤g.hi)) l.rest
    have a : l.taken.length+l.rest.length=P.length ∧ l.visits=l.taken.length+1 := readWhile_cost _ _
    have b : m.taken.length+m.rest.length=l.rest.length ∧ m.visits=m.taken.length+1 := readWhile_cost _ _
    have := ih m.rest
    change l.visits+m.visits+l.taken.length+(scan G m.rest).cost+1≤2*P.length+3*(G.length+1)+1
    omega

private theorem split_read {α} (f : α→Bool) (P : List α) : (readWhile f P).taken++(readWhile f P).rest=P := by
  induction P with
  | nil => rfl
  | cons p P ih => cases eq : f p <;> simp [readWhile,eq,ih]

theorem spec (G : List CutGuard) (P : List Point) (ord : Ordered G) (inc : Increasing P) :
    (scan G P).hit.Sublist G ∧ (scan G P).free.Sublist P ∧
    (∀g,g∈(scan G P).hit ↔ g∈G ∧ ∃p∈P,CutHits g p) ∧
    (∀p,p∈(scan G P).free ↔ p∈P ∧ ∀g∈G,¬CutHits g p) := by
  induction G generalizing P with
  | nil => simp [scan]
  | cons g G ih =>
    let l := readWhile (fun p : Point => decide (p.1<g.lo)) P
    let m := readWhile (fun p : Point => decide (p.1≤g.hi)) l.rest
    have L := readWhile_spec (fun p : Point => decide (p.1<g.lo)) P inc (by simp;grind)
    change l.taken=_ ∧ l.rest=_ at L
    have M := readWhile_spec (fun p : Point => decide (p.1≤g.hi)) l.rest (L.2 ▸ inc.filter _) (by simp;grind)
    change m.taken=_ ∧ m.rest=_ at M
    have all_ : l.taken++(m.taken++m.rest)=P := by rw [show m.taken++m.rest=l.rest from split_read _ _,show l.taken++l.rest=P from split_read _ _]
    have light (p) (mem : p∈l.taken) : p.1<g.lo := by rw [L.1] at mem;exact of_decide_eq_true (List.mem_filter.mp mem).2
    have mid (p) (mem : p∈m.taken) : CutHits g p := by
      rw [M.1,L.2] at mem;simp only [List.mem_filter,Bool.not_eq_true',decide_eq_false_iff_not,not_lt,decide_eq_true_eq] at mem;exact ⟨mem.1.2,mem.2⟩
    have far (p) (mem : p∈m.rest) : g.hi<p.1 := by rw [M.2] at mem;simpa using (List.mem_filter.mp mem).2
    have tailOrder : Increasing m.rest := M.2 ▸ L.2 ▸ (inc.filter _).filter _
    obtain ⟨keep,free,touched,out⟩ := ih _ (List.pairwise_cons.mp ord).2 tailOrder
    have whole (p : Point) : p∈P ↔ p∈l.taken ∨ p∈m.taken ∨ p∈m.rest := by rw [←all_];simp only [List.mem_append]
    have later (j) (mem : j∈G) : g.hi<j.lo := (List.pairwise_cons.mp ord).1 j mem
    have belongs : (∃p∈P,CutHits g p) ↔ m.taken≠[] := by
      constructor
      · rintro ⟨p,hp,hl,hr⟩ nil_
        rcases (whole p).mp hp with h|h|h
        · exact (light p h).not_ge hl
        · simp [nil_] at h
        · exact (far _ h).not_ge hr
      · intro ne;obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ ne
        exact ⟨p,(whole p).mpr (.inr (.inl hp)),mid _ hp⟩
    have survive (j) (hj : j∈G) : (∃p∈P,CutHits j p) ↔ ∃p∈m.rest,CutHits j p := by
      constructor
      · rintro ⟨p,mem,h⟩
        refine ⟨p,?_,h⟩;rcases (whole p).mp mem with z|z|z
        · exact ((light _ z).trans_le (g.width.trans (later j hj).le)).not_ge h.1 |>.elim
        · exact (((mid _ z).2.trans_lt (later j hj)).not_ge h.1).elim
        · exact z
      · rintro ⟨p,z,h⟩;exact ⟨p,(whole p).mpr (.inr (.inr z)),h⟩
    have excl (j) (mem : j∈G) : j≠g := fun eq => (later j mem).not_ge (eq ▸ g.width)
    change (if m.taken.isEmpty then (scan G m.rest).hit else g::(scan G m.rest).hit).Sublist _ ∧
      (l.taken++(scan G m.rest).free).Sublist _ ∧
      (∀j,j∈(if m.taken.isEmpty then (scan G m.rest).hit else g::(scan G m.rest).hit) ↔ _) ∧
      (∀p,p∈l.taken++(scan G m.rest).free ↔ _)
    refine ⟨?_,all_ ▸ (free.trans (List.sublist_append_right m.taken m.rest)).append_left l.taken,?_,?_⟩
    · split <;> first | exact keep.cons _ | exact keep.cons_cons _
    · intro j
      by_cases eq : j=g
      · subst j
        have absent : g∉(scan G m.rest).hit := fun z => excl g ((touched g).mp z).1 rfl
        by_cases empty : m.taken=[] <;> simp [empty,belongs,absent]
      · by_cases old : j∈G
        · by_cases empty : m.taken=[] <;> simp [empty,touched,eq,old,survive j old]
        · have absent : j∉(scan G m.rest).hit := fun h => old ((touched j).mp h).1
          by_cases empty : m.taken=[] <;> simp [empty,eq,old,absent]
    · intro p;rw [List.mem_append,out,whole]
      constructor
      · rintro (z|⟨z,free_⟩)
        · exact ⟨.inl z,fun j hj h => (List.mem_cons.mp hj).elim (fun eq => (light _ z).not_ge (eq ▸ h.1))
            (fun mem => ((light _ z).trans_le (g.width.trans (later j mem).le)).not_ge h.1)⟩
        · exact ⟨.inr (.inr z),fun j hj => (List.mem_cons.mp hj).elim (fun eq h => (far _ z).not_ge (eq ▸ h.2)) (free_ j)⟩
      · rintro ⟨(z|z|z),free_⟩
        · exact .inl z
        · exact (free_ _ List.mem_cons_self (mid _ z)).elim
        · exact .inr ⟨z,fun j mem => free_ j (List.mem_cons_of_mem _ mem)⟩

end DCH.Merger.ShortcutGuardScan
