module

public import DCH.IntervalTree.AddressTree
import Mathlib.Tactic

/-! An intrusive doubly linked list of line handles at each node.
Canonical and actual membership use independent copies of these links.
Moving an entry changes a constant number of pointer fields. Enumeration
follows next references and visits exactly the members of the list. -/

@[expose] public section
namespace DCH.IntervalTree.Incidence
open Cslib.Algorithms.Lean

inductive Ref
  | head (node : ℕ)
  | line (handle : ℕ)
  deriving DecidableEq

abbrev Book := ℕ → List ℕ
abbrev Edge := Ref × Ref

def walk (a : Ref) : List Ref → List Edge
  | [] => []
  | b::xs => (a,b)::walk b xs

def edges (u : ℕ) (xs : List ℕ) := walk (.head u) (xs.map Ref.line ++ [.head u])

theorem walk_append (a : Ref) (xs ys : List Ref) :
    walk a (xs++ys) = walk a xs ++ walk (xs.getLastD a) ys := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,walk,List.cons.injEq,true_and,ih]
    cases xs <;> simp [List.getLastD]

theorem walk_members (a : Ref) (xs : List Ref) (p q : Ref) (h : (p,q) ∈ walk a xs) :
    (p=a ∨ p∈xs) ∧ q∈xs := by
  induction xs generalizing a with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp h with eq|rest
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq; simp
    · obtain ⟨p',q'⟩ := ih x rest
      exact ⟨Or.inr (List.mem_cons.mpr p'),List.mem_cons_of_mem _ q'⟩

theorem edge_line {u i : ℕ} {xs : List ℕ} {a b : Ref} (inside : (a,b) ∈ edges u xs)
    (which : a=.line i ∨ b=.line i) : i ∈ xs := by
  have inf := walk_members _ _ _ _ inside
  rcases which with rfl|rfl <;> simpa using (show Ref.line i ∈ xs.map Ref.line ++ [.head u] from by
    first | exact inf.1.resolve_left (by simp) | exact inf.2)

structure Fields where
  next : Ref → Ref
  prev : Ref → Ref
  owner : ℕ → Option ℕ
  count : ℕ → ℕ

def empty : Fields := ⟨id,id,fun _ => none,fun _ => 0⟩

structure Rep (m : Fields) (book : Book) : Prop where
  unique : ∀ u, (book u).Nodup
  owns : ∀ i u, m.owner i = some u ↔ i ∈ book u
  size : ∀ u, m.count u = (book u).length
  linked : ∀ u a b, (a,b) ∈ edges u (book u) → m.next a=b ∧ m.prev b=a

theorem empty_rep : Rep empty (fun _ => []) :=
  ⟨fun _ => List.nodup_nil,by simp [empty],by simp [empty],fun u a b h => by obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h); exact ⟨rfl,rfl⟩⟩

def unlink (m : Fields) (i : ℕ) : TimeM ℕ Fields :=
  match m.owner i with
  | none => ⟨m,1⟩
  | some u =>
    let p := m.prev (.line i)
    let n := m.next (.line i)
    ⟨⟨Function.update m.next p n,Function.update m.prev n p,Function.update m.owner i none,
      Function.update m.count u (m.count u - 1)⟩,9⟩

def prepend (m : Fields) (u i : ℕ) : TimeM ℕ Fields :=
  let root := Ref.head u
  let line := Ref.line i
  let n := m.next root
  ⟨⟨Function.update (Function.update m.next root line) line n,
    Function.update (Function.update m.prev n line) line root,
    Function.update m.owner i (some u),Function.update m.count u (m.count u+1)⟩,10⟩

/-- The two displayed edges are precisely those removed when the known
line is unlinked. The remaining leading and trailing share their old links. -/
theorem cut_edges (u i : ℕ) (before after : List ℕ) :
    ∃ p n leading trailing,
      edges u (before++i::after) = leading++[(p,.line i),(.line i,n)]++trailing ∧
      edges u (before++after) = leading++[(p,n)]++trailing := by
  let pool := after.map Ref.line ++ [.head u]
  obtain ⟨n,tail,he⟩ := List.exists_cons_of_ne_nil (show pool≠[] by simp [pool])
  let start := Ref.head u
  let pref := before.map Ref.line
  let p := pref.getLastD start
  refine ⟨p,n,walk start pref,walk n tail,?_,?_⟩
  · change walk start _ = _
    rw [List.map_append,List.append_assoc,walk_append]; simp only [List.map_cons,List.cons_append]
    change walk start pref++walk p (.line i::pool) = _
    rw [he]; simp [walk,List.append_assoc]
  · change walk start _ = _
    rw [List.map_append,List.append_assoc,walk_append]
    change walk start pref++walk p pool = _
    rw [he]; simp [walk,List.append_assoc]

/-- Cut a known handle directly through its saved predecessor and
successor. The representation also covers a one-element list. -/
theorem unlink_ok {m : Fields} {book : Book} (rep : Rep m book) (i u : ℕ) (owned : m.owner i = some u)
    (before after : List ℕ) (atLine : book u = before++i::after) :
    Rep (unlink m i).ret (Function.update book u (before++after)) ∧ (unlink m i).time=9 := by
  let updated := Function.update book u (before++after)
  have nodup := atLine ▸ rep.unique u
  have ⟨nd,tail,apart⟩ := List.nodup_append.mp nodup
  have missL : i ∉ before := fun hit => apart _ hit _ List.mem_cons_self rfl
  have missR := (List.nodup_cons.mp tail).1
  have fresh : i ∉ before++after := by simp [missL,missR]
  have newList : (before++after).Nodup := List.nodup_append.mpr ⟨nd,(List.nodup_cons.mp tail).2,fun a ha b hb => apart a ha b (List.mem_cons_of_mem _ hb)⟩
  have old i' k (ne : k≠u) : i' ∈ updated k ↔ i' ∈ book k := by simp [updated,ne]
  have members (j k : ℕ) : j ∈ updated k ↔ j≠i ∧ j ∈ book k := by
    by_cases eq : k=u
    · subst k; simp only [updated,Function.update_self,atLine,List.mem_append,List.mem_cons]
      by_cases line : j=i
      · subst j; simp [missL,missR]
      · simp [line]
    · rw [old j k eq]; refine ⟨fun h => ⟨?_,h⟩,And.right⟩
      intro same; subst j; exact eq (Option.some.inj (((rep.owns i k).mpr h).symm.trans owned))
  obtain ⟨p,n,left,right,was,now⟩ := cut_edges u i before after
  have src : m.next p = .line i ∧ m.prev (.line i) = p :=
    rep.linked u _ _ (by rw [atLine,was]; simp)
  have dst : m.next (.line i) = n ∧ m.prev n = .line i :=
    rep.linked u _ _ (by rw [atLine,was]; simp)
  refine ⟨⟨?_,?_,?_,?_⟩,by simp [unlink,owned]⟩
  · intro k; by_cases eq : k=u
    · subst k; simpa using newList
    · simpa [Function.update_of_ne eq] using rep.unique k
  · intro j k; change _ ↔ j ∈ updated k
    rw [members]; by_cases eq : j=i <;> simp [unlink,owned,eq,rep.owns]
  · intro k; by_cases eq : k=u
    · subst k; simp [unlink,owned,rep.size,atLine]
    · simp [unlink,owned,eq,rep.size]
  · intro k a b member
    change (a,b) ∈ edges k (updated k) at member
    have safe (e : (a,b) ∈ edges k (book k)) : (unlink m i).ret.next a=b ∧ (unlink m i).ret.prev b=a := by
      obtain ⟨forward,back⟩ := rep.linked k a b e
      have absent : i ∉ updated k := fun hit => (members i k).mp hit |>.1 rfl
      have ai : a≠.line i := fun h => absent (edge_line member (Or.inl h))
      have bi : b≠.line i := fun h => absent (edge_line member (Or.inr h))
      have ap : a≠p := fun same => bi (forward.symm.trans (same ▸ src.1))
      have bn : b≠n := fun same => ai (back.symm.trans (same ▸ dst.2))
      simp [unlink,owned,src.2,dst.1,ap,bn,forward,back]
    by_cases eq : k=u
    · subst k; rw [show updated u = _ from Function.update_self ..,now] at member
      rcases List.mem_append.mp member with start|endPart
      · rcases List.mem_append.mp start with leading|newEdge
        · apply safe; rw [atLine,was]; simp [leading]
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp newEdge)
          simp [unlink,owned,src.2,dst.1]
      · apply safe; rw [atLine,was]; simp [endPart]
    · exact safe (by simpa [updated,eq] using member)

end DCH.IntervalTree.Incidence
