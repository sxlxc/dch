module

public import DCH.Kinetic.ChainTree

/-! If a leaf is replaced by several adjacent leaves, carry a list of
packed roots up its old search path. Each level at least halves their
number, apart from two old siblings. A one-child underflow borrows the
neighboring branch and repacks its two or three children. -/

@[expose] public section

namespace DCH.Kinetic.ChainTree

inductive Patch (α : Type) : ℕ → Type
  | roots {h} (xs : List (Tree α h)) : Patch α h
  | thin {h} (only : Tree α h) : Patch α (h+1)

def Patch.items {α h} : Patch α h → List α
  | .roots xs => contents xs
  | .thin a => ChainTree.items a

def Patch.width {α h} : Patch α h → ℕ
  | .roots xs => xs.length
  | .thin _ => 1

def packUp {α h} : List (Tree α h) → Patch α (h+1)
  | [] => .roots []
  | [a] => .thin a
  | a::b::xs => .roots (pack a b xs)

theorem packUp_spec {α h} (xs : List (Tree α h)) :
    (packUp xs).items = contents xs ∧ 2*(packUp xs).width ≤ xs.length+1 := by
  match xs with
  | [] => exact ⟨rfl,by change 0 ≤ 1; decide⟩
  | [a] => exact ⟨by simp [packUp,Patch.items,contents,items],le_rfl⟩
  | a::b::rest =>
    obtain ⟨data,cost,_⟩ := pack_spec a b rest
    exact ⟨data,cost.trans (by simp)⟩

/-- The closest sibling and any further siblings, in leaf order. -/
inductive Outside (T : Type)
  | left (before : List T) (neighbor : T) (after_ : List T)
  | right (neighbor : T) (after_ : List T)

def Outside.before {T} : Outside T → List T
  | .left l a _ => l++[a]
  | .right .. => []

def Outside.after_ {T} : Outside T → List T
  | .left _ _ r => r
  | .right a r => a::r

def Outside.size {T} (o : Outside T) := o.before.length+o.after_.length

def fixLeft {α h} (other : Tree α (h+1)) (x : Tree α h) : List (Tree α (h+1)) :=
  match other.children with
  | .two a b => [node (.three a b x)]
  | .three a b c => [node (.two a b),node (.two c x)]

def fixRight {α h} (x : Tree α h) (other : Tree α (h+1)) : List (Tree α (h+1)) :=
  match other.children with
  | .two a b => [node (.three x a b)]
  | .three a b c => [node (.two x a),node (.two b c)]

theorem fixLeft_spec {α h} (other : Tree α (h+1)) (x : Tree α h) :
    contents (fixLeft other x) = items other ++ items x ∧ (fixLeft other x).length ≤ 2 := by
  obtain ⟨c,_,_,rfl,rfl⟩ := other
  cases c with
  | two a b =>
    constructor
    · change (items a ++ (items b ++ (items x ++ []))) ++ [] = (items a ++ (items b ++ [])) ++ items x
      simp [List.append_assoc]
    · exact Nat.le_succ _
  | three a b c =>
    constructor
    · change (items a ++ (items b ++ [])) ++ ((items c ++ (items x ++ [])) ++ []) =
        (items a ++ (items b ++ (items c ++ []))) ++ items x
      simp [List.append_assoc]
    · exact le_rfl

theorem fixRight_spec {α h} (x : Tree α h) (other : Tree α (h+1)) :
    contents (fixRight x other) = items x ++ items other ∧ (fixRight x other).length ≤ 2 := by
  obtain ⟨c,_,_,rfl,rfl⟩ := other
  cases c with
  | two a b =>
    constructor
    · change (items x ++ (items a ++ (items b ++ []))) ++ [] = items x ++ (items a ++ (items b ++ []))
      simp
    · exact Nat.le_succ _
  | three a b c =>
    constructor
    · change (items x ++ (items a ++ [])) ++ ((items b ++ (items c ++ [])) ++ []) =
        items x ++ (items a ++ (items b ++ (items c ++ [])))
      simp [List.append_assoc]
    · exact le_rfl

def stitch {α h} (p : Patch α h) (o : Outside (Tree α h)) : List (Tree α h) :=
  match p with
  | .roots xs => o.before++xs++o.after_
  | .thin x =>
    match o with
    | .left ls a rs => ls++fixLeft a x++rs
    | .right b rs => fixRight x b++rs

theorem stitch_spec {α h} (p : Patch α h) (o : Outside (Tree α h)) :
    contents (stitch p o) = contents o.before ++ p.items ++ contents o.after_ ∧
    (stitch p o).length ≤ p.width + o.size := by
  cases p with
  | roots xs => simp [stitch,contents,Patch.items,Outside.size,Patch.width]; omega
  | thin x =>
    cases o with
    | left ls a rs =>
      obtain ⟨ok,sz⟩ := fixLeft_spec a x
      simp only [stitch,contents,List.flatMap_append] at ok ⊢
      rw [ok]; simp [Outside.before,Outside.after_,Outside.size,Patch.items,Patch.width,items,List.append_assoc]; omega
    | right b rs =>
      obtain ⟨ok,sz⟩ := fixRight_spec x b
      simp only [stitch,contents,List.flatMap_append] at ok ⊢
      rw [ok]; simp [Outside.before,Outside.after_,Outside.size,Patch.items,Patch.width,items,List.append_assoc]; omega

def install {α h} (p : Patch α h) (o : Outside (Tree α h)) :=
  let xs := stitch p o
  (packUp xs,4*xs.length+12)

theorem install_spec {α h} (p : Patch α h) (o : Outside (Tree α h)) (sz : o.size ≤ 2) :
    (install p o).1.items = contents o.before ++ p.items ++ contents o.after_ ∧
    (install p o).2+8*(install p o).1.width ≤ 8*p.width+32 := by
  obtain ⟨chain,n⟩ := stitch_spec p o
  obtain ⟨chain',n'⟩ := packUp_spec (stitch p o)
  exact ⟨chain'.trans chain,by change 4*(stitch p o).length+12+8*(packUp (stitch p o)).width ≤ _; omega⟩

end DCH.Kinetic.ChainTree
