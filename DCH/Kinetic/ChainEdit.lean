module

public import DCH.Kinetic.ChainPacking

/-! Splicing a consecutive batch in the searchable root chain. The search
examines at most two cached separator records per level. Packing follows
this same path back up and charges the newly packed forest by its width. -/

@[expose] public section

namespace DCH.Kinetic.ChainTree

structure Pick {T} (c : Children T) where
  child : T
  outside : Outside T
  equation : c.list = outside.before ++ child :: outside.after_
  small : outside.size ≤ 2

def choose {T} (test : T → Bool) : (c : Children T) → Pick c
  | .two a b =>
    if test a then ⟨a,.right b [],rfl,by change 1 ≤ 2; decide⟩ else ⟨b,.left [] a [],rfl,by change 1 ≤ 2; decide⟩
  | .three a b c =>
    if test a then ⟨a,.right b [c],rfl,le_rfl⟩
    else if test b then ⟨b,.left [] a [c],rfl,le_rfl⟩
    else ⟨c,.left [a] b [],rfl,le_rfl⟩

def findLeaf {α} (test : α → Bool) : {h : ℕ} → Tree α h → α
  | 0, t => t
  | _+1, t => findLeaf test (choose (fun x => test (last x)) t.children).child

/-- Only the returned leaf is replaced. The caller can use an empty,
singleton or arbitrarily long ordered replacement list. -/
def edit {α} (test : α → Bool) (fresh : List α) : {h : ℕ} → Tree α h → Patch α h × ℕ
  | 0, _ => (.roots fresh,1)
  | _+1, t =>
    let choice := choose (fun x => test (last x)) t.children
    let next := edit test fresh choice.child
    let up := install next.1 choice.outside
    (up.1,next.2+up.2+3)

theorem edit_ok {α} (test : α → Bool) (fresh : List α) : ∀ {h} (t : Tree α h),
    (∃ l r, items t = l ++ findLeaf test t :: r ∧ (edit test fresh t).1.items = l ++ fresh ++ r) ∧
    (edit test fresh t).2+8*(edit test fresh t).1.width ≤ 1+35*h+8*fresh.length := by
  intro h
  induction h with
  | zero =>
    intro t
    refine ⟨⟨[],[],rfl,?_⟩,by exact le_rfl⟩
    change fresh.flatMap (fun x => [x]) = ([] ++ fresh ++ [])
    simp
  | succ h ih =>
    intro t
    let s := choose (fun x => test (last x)) t.children
    obtain ⟨⟨l,r,before,after'⟩,cost⟩ := ih s.child
    obtain ⟨up,tc⟩ := install_spec (edit test fresh s.child).1 s.outside s.small
    have eq : items t = contents s.outside.before ++ items s.child ++ contents s.outside.after_ := by
      change contents t.children.list = _
      rw [s.equation]
      simp [contents,items,List.append_assoc]
    refine ⟨⟨contents s.outside.before++l,r++contents s.outside.after_,?_,?_⟩,?_⟩
    · rw [eq,before]
      change _ = _ ++ (findLeaf test s.child) :: _
      simp [List.append_assoc]
    · change (install (edit test fresh s.child).1 s.outside).1.items = _
      rw [up,after']; simp [List.append_assoc]
    · change (edit test fresh s.child).2 + (install (edit test fresh s.child).1 s.outside).2+3 +
        8*(install (edit test fresh s.child).1 s.outside).1.width ≤ _
      omega

/-- Complete bulk loading once the old search path has been exhausted.
The width drops by a factor of at least two at every new root level. -/
def finishRoots {α h} (xs : List (Tree α h)) :
    {out : Option (Root α) × ℕ // sequence out.1 = contents xs ∧ out.2 ≤ 8*xs.length+1} :=
  match xs with
  | [] => ⟨(none,1),rfl,le_rfl⟩
  | [a] => ⟨(some ⟨h,a⟩,1),by simp [sequence,contents,items],by change 1 ≤ 9; decide⟩
  | a::b::rest =>
    let ys := pack a b rest
    have facts := pack_spec a b rest
    have less : ys.length < (a::b::rest).length := by
      have := facts.2.1
      change 2*ys.length ≤ rest.length+2 at this
      simp only [List.length_cons]
      omega
    let out := finishRoots ys
    ⟨(out.val.1,out.val.2+4*(a::b::rest).length),out.property.1.trans facts.1,by
      have bound := out.property.2
      change _ ≤ 8*ys.length+1 at bound
      have count := facts.2.1
      change 2*ys.length ≤ rest.length+2 at count
      change out.val.2 + 4*(a::b::rest).length ≤ _
      simp only [List.length_cons]; omega⟩
termination_by xs.length

def finish {α h} (p : Patch α h) : Option (Root α) × ℕ :=
  match p with
  | .roots xs => (finishRoots xs).val
  | .thin x => (some ⟨_,x⟩,1)

theorem finish_ok {α h} (p : Patch α h) :
    sequence (finish p).1 = p.items ∧ (finish p).2 ≤ 8*p.width+1 := by
  cases p with
  | roots xs => exact (finishRoots xs).property
  | thin x => exact ⟨rfl,by change 1 ≤ 9; decide⟩

def replace {α} (t : Root α) (test : α → Bool) (fresh : List α) : Option (Root α) × ℕ :=
  let changed := edit test fresh t.tree
  let root := finish changed.1
  (root.1,changed.2+root.2)

theorem replace_ok {α} (t : Root α) (test : α → Bool) (fresh : List α) :
    (∃ l r, sequence (some t) = l ++ findLeaf test t.tree :: r ∧
      sequence (replace t test fresh).1 = l ++ fresh ++ r) ∧
    (replace t test fresh).2 ≤ 35*(sequence (some t)).length.log2 + 8*fresh.length + 2 := by
  obtain ⟨⟨l,r,h₁,h₂⟩,cost⟩ := edit_ok test fresh t.tree
  obtain ⟨data,tc⟩ := finish_ok (edit test fresh t.tree).1
  have heightBound := height_le (some t)
  change t.height ≤ _ at heightBound
  exact ⟨⟨l,r,h₁,data.trans h₂⟩,by change (edit test fresh t.tree).2+(finish (edit test fresh t.tree).1).2 ≤ _; omega⟩

end DCH.Kinetic.ChainTree
