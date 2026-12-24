module

public import DCH.Splitter.JoinState
public import DCH.FingerTree.Cut
import Mathlib.Tactic

/-! Endpoint deletion on an open handle. Follow the requested side of the
rope. Within a balanced component, recover an extreme leaf zipper and run
the verified underflow repair. Unaffected rope nodes and subtrees are reused. -/

@[expose] public section
namespace DCH.FingerTree
variable {α : Type*}

def Path.rebuildRoot {h : ℕ} (p : Path α h) (t : Tree α h) :
    {r : Root α // r.tree.items = p.fill t.items ∧ r.tree.credit = p.credit+t.credit ∧
      r.height = p.depth+h} :=
  match p with
  | .top => ⟨⟨h,t⟩,rfl,(Nat.zero_add _).symm,(Nat.zero_add _).symm⟩
  | .up l r hs out => by
    let cs := l++[t]++r
    have hn : cs.length = l.length+r.length+1 := by simp [cs]; omega
    let par := Tree.node cs (by rw [hn]; omega)
    let z := out.rebuildRoot par
    refine ⟨z.val,z.property.1.trans ?_,z.property.2.1.trans ?_,z.property.2.2.trans ?_⟩
    · change out.fill (cs.flatMap Tree.items) = _
      simp [cs,Path.fill,List.append_assoc]
    · change out.credit+(degreeCredit cs.length+(cs.map Tree.credit).sum) = _
      rw [hn]
      simp [cs,Path.credit]
      omega
    · simp only [Path.depth]; omega

def Cursor.endView (c : Cursor α) (side : Side) :
    {e : EndView α side // e.root.items = c.items ∧ e.root.credit = c.credit} :=
  let t := c.path.rebuildRoot c.focus
  ⟨EndView.ofRoot side t.val.tree,t.property.1,t.property.2.1⟩

def Side.front (s : Side) (xs : List α) := match s with | .left => xs.head? | .right => xs.getLast?
def Side.rest (s : Side) (xs : List α) := match s with | .left => xs.tail | .right => xs.dropLast

theorem EndView.sequence (e : EndView α side) :
    side.front e.root.items = some e.leaf ∧ side.rest e.root.items = e.path.fill [] := by
  rw [←e.items,e.path.fill_eq,e.path.fill_eq]
  cases side with
  | left => simp [Side.front,Side.rest,e.path.before_of_extreme e.extreme]
  | right => simp [Side.front,Side.rest,e.path.after_of_extreme e.extreme]

def Cursor.popEnd (c : Cursor α) (side : Side) :
    {r : α × Option (Cursor α) // some r.1 = side.front c.items ∧
      remainingItems r.2 = side.rest c.items} :=
  let e := c.endView side
  let q := delete e.val.path
  ⟨(e.val.leaf,q.val.1),e.val.sequence.1.symm.trans (congrArg side.front e.property.1),
    q.property.1.trans (e.val.sequence.2.symm.trans (congrArg side.rest e.property.1))⟩

end DCH.FingerTree

namespace DCH.SplitterJoin
open FingerTree
variable {α : Type*}

/-- Collapse an empty branch immediately when rebuilding a rope. -/
def Rope.concat (a b : Rope α) : Rope α :=
  match a,b with | .empty,b => b | a,.empty => a | a,b => .append a b

@[simp] theorem Rope.concat_items (a b : Rope α) : (a.concat b).items = a.items++b.items := by
  cases a <;> cases b <;> simp [concat,items]

def Rope.wrap : Option (Cursor α) → Rope α | none => .empty | some c => .balanced c

@[simp] theorem Rope.wrap_items (c : Option (Cursor α)) : (wrap c).items = remainingItems c := by
  cases c <;> rfl

/-- Deletion exposes the removed payload exactly when the sequence was nonempty. -/
structure Pop (s : Side) (a : Rope α) where
  value : Option α
  tree : Rope α
  value_ok : value = s.front a.items
  tree_ok : tree.items = s.rest a.items

def Rope.pop (s : Side) : (a : Rope α) → Pop s a
  | .empty => ⟨none,.empty,by cases s <;> rfl,by cases s <;> rfl⟩
  | .leaf x => ⟨some x,.empty,by cases s <;> rfl,by cases s <;> rfl⟩
  | .balanced c =>
    let q := c.popEnd s
    ⟨some q.val.1,wrap q.val.2,q.property.1,(wrap_items _).trans q.property.2⟩
  | .window ⟨f,i,0⟩ => ⟨none,.empty,by cases s <;> rfl,by cases s <;> rfl⟩
  | .window ⟨f,i,n+1⟩ => by
    cases s with
    | left =>
      refine ⟨some (f i),.window ⟨f,i+1,n⟩,?_,?_⟩ <;> simp [items,Side.front,Side.rest,Window.from_left]
    | right =>
      refine ⟨some (f (i+n)),.window ⟨f,i,n⟩,?_,?_⟩ <;> simp [items,Side.front,Side.rest,Window.from_right]
  | .append a b => by
    cases s with
    | left =>
      let p := a.pop .left
      match he : p.value with
      | none =>
        have ha : a.items = [] := List.head?_eq_none_iff.mp (p.value_ok.symm.trans he)
        let z := b.pop .left
        exact ⟨z.value,z.tree,by simpa [items,ha] using z.value_ok,by simpa [items,ha] using z.tree_ok⟩
      | some x =>
        have ha : a.items ≠ [] := by
          intro h
          have := p.value_ok.symm.trans he
          simp [Side.front,h] at this
        have hp : a.items.head? = some x := p.value_ok.symm.trans he
        exact ⟨some x,p.tree.concat b,by simp [items,Side.front,hp],
          by simp [items,Side.rest,List.tail_append_of_ne_nil ha,p.tree_ok]⟩
    | right =>
      let p := b.pop .right
      match he : p.value with
      | none =>
        have hb : b.items = [] := List.getLast?_eq_none_iff.mp (p.value_ok.symm.trans he)
        let z := a.pop .right
        exact ⟨z.value,z.tree,by simpa [items,hb] using z.value_ok,by simpa [items,hb] using z.tree_ok⟩
      | some x =>
        have hb : b.items ≠ [] := by
          intro h
          have := p.value_ok.symm.trans he
          simp [Side.front,h] at this
        have hp : b.items.getLast? = some x := p.value_ok.symm.trans he
        exact ⟨some x,a.concat p.tree,by simp [items,Side.front,hp],
          by simp [items,Side.rest,List.dropLast_append_of_ne_nil hb,p.tree_ok]⟩

/-- Retrieve only an extreme payload. The second branch of a concatenation
is visited only if its first candidate branch is empty. -/
def Rope.extremum (s : Side) : (a : Rope α) → {v : Option α // v = s.front a.items}
  | .empty => ⟨none,by cases s <;> rfl⟩
  | .leaf x => ⟨some x,by cases s <;> rfl⟩
  | .balanced c =>
    let e := c.endView s
    ⟨some e.val.leaf,e.val.sequence.1.symm.trans (congrArg s.front e.property.1)⟩
  | .window ⟨f,i,0⟩ => ⟨none,by cases s <;> rfl⟩
  | .window ⟨f,i,n+1⟩ => by
    cases s with
    | left => exact ⟨some (f i),by simp [items,Side.front,Window.from_left]⟩
    | right => exact ⟨some (f (i+n)),by simp [items,Side.front,Window.from_right]⟩
  | .append a b => by
    cases s with
    | left =>
      let x := a.extremum .left
      match hx : x.val with
      | some v => exact ⟨some v,by simp [Side.front,items,show a.items.head? = some v from x.property.symm.trans hx]⟩
      | none =>
        let y := b.extremum .left
        exact ⟨y.val,by simp [Side.front,items,show a.items.head? = none from x.property.symm.trans hx]; exact y.property⟩
    | right =>
      let x := b.extremum .right
      match hx : x.val with
      | some v => exact ⟨some v,by simp [Side.front,items,show b.items.getLast? = some v from x.property.symm.trans hx]⟩
      | none =>
        let y := a.extremum .right
        exact ⟨y.val,by simp [Side.front,items,show b.items.getLast? = none from x.property.symm.trans hx]; exact y.property⟩

def Ends.pop (e : Ends α) (s : Side) : Ends α :=
  match s with
  | .left =>
    let p := e.tree.pop .left
    let newEnd := p.tree.extremum .left
    ⟨p.tree,newEnd.val,if e.size = 1 then none else e.last,e.size-1,newEnd.property,by
      rw [p.tree_ok,e.size_ok,e.last_ok]; exact List.getLast?_tail.symm,by
      rw [p.tree_ok,e.size_ok]; simp [Side.rest]⟩
  | .right =>
    let p := e.tree.pop .right
    let newEnd := p.tree.extremum .right
    ⟨p.tree,if 1 < e.size then e.first else none,newEnd.val,e.size-1,by
      rw [p.tree_ok,e.size_ok,e.first_ok]; exact List.head?_dropLast.symm,newEnd.property,by
      rw [p.tree_ok,e.size_ok]; simp [Side.rest]⟩

theorem Ends.pop_items (e : Ends α) (s : Side) : (e.pop s).tree.items = s.rest e.tree.items :=
  by cases s <;> exact (e.tree.pop _).tree_ok

end DCH.SplitterJoin
