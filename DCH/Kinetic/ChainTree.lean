module

public import DCH.Kinetic.Primary

/-! A leaf-oriented 2--3 tree for the searchable root chain of a
Join--Delete block. A branch stores both endpoint records. The equality
fields certify the cache, so testing a child's endpoint takes one read. -/

@[expose] public section

namespace DCH.Kinetic.ChainTree

inductive Children (T : Type)
  | two (a b : T)
  | three (a b c : T)

def Children.list {T} : Children T → List T
  | .two a b => [a,b]
  | .three a b c => [a,b,c]

def Children.first {T} : Children T → T
  | .two a _ | .three a _ _ => a

def Children.last {T} : Children T → T
  | .two _ b | .three _ _ b => b

structure Level (α : Type) where
  Obj : Type
  items : Obj → List α
  first : Obj → α
  last : Obj → α
  first_ok : ∀ t, (items t).head? = some (first t)
  last_ok : ∀ t, (items t).getLast? = some (last t)
  records : Obj → ℕ

structure Branch {α} (L : Level α) where
  children : Children L.Obj
  first : α
  last : α
  first_eq : first = L.first children.first
  last_eq : last = L.last children.last

def branch {α} (L : Level α) (c : Children L.Obj) : Branch L :=
  ⟨c,L.first c.first,L.last c.last,rfl,rfl⟩

def parent {α} (L : Level α) : Level α where
  Obj := Branch L
  items b := b.children.list.flatMap L.items
  first := Branch.first
  last := Branch.last
  first_ok := by
    rintro ⟨c,_,_,rfl,rfl⟩
    cases c <;> simp [Children.list,Children.first,List.head?_append,L.first_ok]
  last_ok := by
    rintro ⟨c,_,_,rfl,rfl⟩
    cases c <;> simp [Children.list,Children.last,List.getLast?_append,L.last_ok]
  records b := (b.children.list.map L.records).sum+1

def level (α : Type) : ℕ → Level α
  | 0 => ⟨α,fun a => [a],id,id,fun _ => rfl,fun _ => rfl,fun _ => 1⟩
  | h+1 => parent (level α h)

abbrev Tree (α : Type) (h : ℕ) := (level α h).Obj

def items {α h} (s : Tree α h) := (level α h).items s
def first {α h} (s : Tree α h) := (level α h).first s
def last {α h} (s : Tree α h) := (level α h).last s
def records {α h} (s : Tree α h) := (level α h).records s

def node {α h} (c : Children (Tree α h)) : Tree α (h+1) := branch (level α h) c

def contents {α h} (xs : List (Tree α h)) := xs.flatMap (level α h).items

@[simp] theorem node_items {α h} (c : Children (Tree α h)) :
    items (h := h+1) (node c) = contents c.list := rfl

theorem size_bounds {α} : ∀ {h} (s : Tree α h),
    2^h ≤ (items s).length ∧ records s+1 ≤ 2*(items s).length := by
  intro h
  induction h with
  | zero => intro s; exact ⟨le_rfl,le_rfl⟩
  | succ h ih =>
    rintro ⟨c,_,_,rfl,rfl⟩
    cases c with
    | two a b =>
      obtain ⟨a₁,a₂⟩ := ih a
      obtain ⟨b₁,b₂⟩ := ih b
      change _ ≤ (contents ([a,b] : List (Tree α h))).length ∧ records a + (records b + 0) + 1 + 1 ≤ 2*(contents ([a,b] : List (Tree α h))).length
      simp only [contents,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,pow_succ]
      change _ ≤ (items a).length + (items b).length ∧ _ ≤ 2*((items a).length+(items b).length)
      omega
    | three a b c =>
      obtain ⟨a₁,a₂⟩ := ih a
      obtain ⟨b₁,b₂⟩ := ih b
      obtain ⟨c₁,c₂⟩ := ih c
      change _ ≤ (contents ([a,b,c] : List (Tree α h))).length ∧ records a + (records b+(records c+0))+1+1 ≤ 2*(contents ([a,b,c] : List (Tree α h))).length
      simp only [contents,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,pow_succ]
      change _ ≤ (items a).length + ((items b).length+(items c).length) ∧
        _ ≤ 2*((items a).length+((items b).length+(items c).length))
      omega

structure Root (α : Type) where
  height : ℕ
  tree : Tree α height

def sequence {α} (r : Option (Root α)) : List α := r.elim [] (fun t => items t.tree)

def height {α} (r : Option (Root α)) : ℕ := r.elim 0 Root.height

theorem height_le {α} (r : Option (Root α)) : height r ≤ (sequence r).length.log2 := by
  cases r with
  | none => rfl
  | some t =>
    have bound := (size_bounds t.tree).1
    change t.height ≤ (items t.tree).length.log2
    exact (Nat.le_log2 (by have := Nat.two_pow_pos t.height; omega)).mpr bound

/-- Linear packing of adjacent pairs, with a final triple when the
number of children is odd. -/
def pack {α h} (a b : Tree α h) : List (Tree α h) → List (Tree α (h+1))
  | [] => [node (.two a b)]
  | [c] => [node (.three a b c)]
  | c::d::rest => node (.two a b) :: pack c d rest

theorem pack_spec {α h} (a b : Tree α h) (xs : List (Tree α h)) :
    contents (h := h+1) (pack a b xs) = contents (h := h) (a::b::xs) ∧
    2*(pack a b xs).length ≤ xs.length+2 ∧ 0 < (pack a b xs).length := by
  match xs with
  | [] => exact ⟨by change contents _ ++ [] = _; simp [contents,node,branch,Children.list],by simp [pack],by simp [pack]⟩
  | [c] => exact ⟨by change contents _ ++ [] = _; simp [contents,node,branch,Children.list],by simp [pack],by simp [pack]⟩
  | c::d::rest =>
    obtain ⟨data,sz,_⟩ := pack_spec c d rest
    constructor
    · change contents ((node (.two a b)) :: pack c d rest) = _
      change contents [a,b] ++ contents (pack c d rest) = _
      rw [data]; simp [contents,List.append_assoc]
    · simp only [pack,List.length_cons]; omega

end DCH.Kinetic.ChainTree
