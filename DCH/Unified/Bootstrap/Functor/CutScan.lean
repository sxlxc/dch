module

public import DCH.Unified.Bootstrap.Functor.AddUpdate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}


open JoinDelete.Physical (Directory)
variable {d : Directory} {m n : Rows 12} {prev h last next : Word}
  {ps : List Point} {is : List ℕ} {p q : Point} {i k : ℕ} {row : Fin 12 → Word}


theorem ScanChain.restart (chain : ScanChain d m prev h last ps is) (nd : is.Nodup)
    (keep : ∀ a ∈ is, ∀ r, m.lookup a = some r → ∃ w, n.lookup a = some w ∧
      w 0 = r 0 ∧ w 1 = r 1 ∧ w 2 = if h = .ptr a then next else r 2) :
    ScanChain d n next h (if h = .nil then next else last) ps is := by
  cases chain with
  | nil => exact .nil
  | @cons _ a r z zs js _ rd tk _ tail =>
    obtain ⟨w, read, t, forward, back⟩ := keep a List.mem_cons_self _ rd
    simp only [reduceCtorEq, ite_false]
    refine .cons read (t.trans tk) (back.trans (ite_eq_left rfl)) ?_
    rw [forward]
    suffices ∀ (prev h last : Word) (ps : List Point) (is : List ℕ),
        ScanChain d m prev h last ps is →
        (∀ k ∈ is, ∀ r, m.lookup k = some r → ∃ w, n.lookup k = some w ∧
          w 0 = r 0 ∧ w 1 = r 1 ∧ w 2 = r 2) → ScanChain d n prev h last ps is by
      apply this _ _ _ _ _ tail
      intro k hk r hit
      obtain ⟨v, look, u0, u1, u2⟩ := keep k (.tail _ hk) _ hit
      have ne : Word.ptr a ≠ .ptr k := fun e => (List.nodup_cons.mp nd).1 ((Word.ptr.inj e).symm ▸ hk)
      exact ⟨_, look, u0, u1, u2.trans (ite_eq_right ne)⟩
    intro prev h last ps is ch
    induction ch with
    | nil => exact fun _ => .nil
    | cons rd tk back _ ih =>
      intro hold
      obtain ⟨_, read, t, f, b⟩ := hold _ List.mem_cons_self _ rd
      exact .cons read (t.trans tk) (b.trans back) (f.symm ▸ ih (fun _ hk => hold _ (.tail _ hk)))

def OnChain (is : List ℕ) (w : Word) := ∃ i ∈ is, w = .ptr i

theorem OnChain.tail (h : OnChain is next) : OnChain (i :: is) next := by
  obtain ⟨k, mem, eq⟩ := h
  exact ⟨k, .tail _ mem, eq⟩

theorem ScanChain.cut (chain : ScanChain d m prev h last ps is)
    (nd : is.Nodup) (outside : ¬OnChain is prev) (distinct : ps.Nodup)
    (hit : (p, i) ∈ ps.zip is) (read : m.lookup i = some row)
    (keep : ∀ a ∈ is, a ≠ i → ∀ r, m.lookup a = some r → ∃ w, n.lookup a = some w ∧
      w 0 = r 0 ∧ w 1 = (if row 2 = .ptr a then row 1 else r 1) ∧
      w 2 = (if row 1 = .ptr a then row 2 else r 2)) :
    (row 2 = prev ∨ OnChain is (row 2)) ∧ (row 1 = .nil ∨ OnChain is (row 1)) ∧
    ScanChain d n prev (if row 2 = prev then row 1 else h)
      (if row 1 = .nil then row 2 else last) (ps.filter (· != p)) (is.filter (· != i)) := by
  induction chain with
  | nil => simp at hit
  | @cons prev a r q qs js last rd tk back tail ih =>
    obtain ⟨no, unique⟩ := List.nodup_cons.mp nd
    obtain ⟨miss, uq⟩ := List.nodup_cons.mp distinct
    have away : ¬OnChain js (.ptr a) := by
      rintro ⟨k, hk, eq⟩
      exact no ((Word.ptr.inj eq).symm ▸ hk)
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hit
    rcases hit with ⟨rfl, rfl⟩ | hit
    · obtain rfl := Option.some.inj (read.symm.trans rd)
      refine ⟨.inl back, ?_, ?_⟩
      · rw [tail.info.1]
        cases js with
        | nil => exact .inl rfl
        | cons => exact .inr ⟨_, .tail _ List.mem_cons_self, rfl⟩
      rw [ite_eq_left back, back, List.filter_cons, List.filter_cons]
      simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
      rw [List.filter_eq_self.mpr (fun z hz => by simp [show z ≠ p from fun e => miss (e ▸ hz)]),
        List.filter_eq_self.mpr (fun z hz => by simp [show z ≠ i from fun e => no (e ▸ hz)])]
      apply tail.restart unique
      intro k hk w lookup
      have ne : k ≠ i := fun e => no (e ▸ hk)
      obtain ⟨_, look, h0, h1, h2⟩ := keep k (.tail _ hk) ne w lookup
      rw [back, ite_eq_right (fun e => outside ⟨k, .tail _ hk, e⟩)] at h1
      exact ⟨_, look, h0, h1, by rw [h2, back]⟩
    · obtain ⟨hq, hi⟩ := List.of_mem_zip hit
      have ne : a ≠ i := fun e => no (e.symm ▸ hi)
      have diff : q ≠ p := fun e => miss (e.symm ▸ hq)
      obtain ⟨left, right, rest⟩ := ih unique away uq hit (fun _ hk => keep _ (.tail _ hk))
      have before : OnChain (a :: js) (row 2) := left.elim
        (fun h => ⟨a, List.mem_cons_self, h⟩) OnChain.tail
      have later : row 1 ≠ .ptr a := by
        intro eq
        rw [eq] at right
        exact away (right.resolve_left (by simp))
      obtain ⟨w, look, h0, h1, h2⟩ := keep a List.mem_cons_self ne _ rd
      rw [ite_eq_right later] at h2
      refine ⟨.inr before, right.imp_right OnChain.tail, ?_⟩
      rw [ite_eq_right (fun (e : row 2 = prev) => outside (e ▸ before))]
      simp only [List.filter_cons, bne_iff_ne, ite_eq_left ne, ite_eq_left diff]
      exact .cons look (h0.trans tk) (h2.trans back) (h1.symm ▸ rest)

end DCH.Unified.Bootstrap.Functor
