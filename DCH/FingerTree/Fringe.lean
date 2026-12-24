module

public import DCH.FingerTree.CutDepth
import Mathlib.Tactic

/-! Exact navigation costs for the split fringes. Grafting into a sibling
pays for the increase of the fringe's root height; these increases telescope
over the ascent. All numbers of children per step are bounded by four. -/

@[expose] public section
namespace DCH.FingerTree
variable {α : Type*} {h : ℕ}

def Fringe.depth (f : Fringe α h) := f.root.elim 0 Root.height
def Fringe.credit (f : Fringe α h) := f.root.elim 0 (fun r => r.tree.credit)
theorem Fringe.depth_le (f : Fringe α h) : f.depth ≤ h := by
  cases he : f.root with
  | none => simp [depth,he]
  | some r => simpa [depth,he] using f.height r (by simp [he])

theorem packedRoot_cost (cs : List (Tree α h)) (hs : cs.length ≤ 4) :
    let z := (packedRoot cs hs).val
    z.credit ≤ (cs.map Tree.credit).sum+2 ∧ (cs ≠ [] → h ≤ z.depth) := by
  cases cs with
  | nil => simp [packedRoot,Fringe.credit]
  | cons a rest =>
    cases rest with
    | nil => simp [packedRoot,Fringe.credit,Fringe.depth]
    | cons b rest =>
      change degreeCredit (a::b::rest).length + ((a::b::rest).map Tree.credit).sum ≤
        ((a::b::rest).map Tree.credit).sum+2 ∧ _
      exact ⟨by have := credit_le_two (a::b::rest).length; omega,fun _ => Nat.le_succ _⟩

structure FringeStep (side : Side) (ss : List (Tree α h)) (f : Fringe α h) where
  out : Fringe α (h+1)
  visits : ℕ
  items : out.items = side.adjoin (ss.flatMap Tree.items) f.items
  depth : f.depth ≤ out.depth
  positive : f.root ≠ none → out.root ≠ none
  reaches : ss ≠ [] → h ≤ out.depth
  bound : visits+out.credit+3*f.depth ≤ f.credit+(ss.map Tree.credit).sum+3*out.depth+4

/-- Add the next group of siblings and retain the graft's actual step count. -/
def fringeStep (side : Side) (siblings : List (Tree α h)) (n : siblings.length ≤ 3)
    (f : Fringe α h) : FringeStep side siblings f := by
  cases hf : f.root with
  | none =>
    let z := packedRoot siblings (by omega)
    have hc := (packedRoot_cost siblings (by omega : siblings.length ≤ 4)).1
    change z.val.credit ≤ _ at hc
    refine ⟨z.val,1,z.property.trans ?_,?_,by simp [hf],(packedRoot_cost _ _).2,?_⟩
    · cases side <;> simp [Side.adjoin,Fringe.items,hf]
    · simp [Fringe.depth,hf]
    · simp [Fringe.depth,Fringe.credit,hf] at *
      omega
  | some root =>
    have hle := f.height root (by simp [hf])
    have hdepth : f.depth = root.height := by simp [Fringe.depth,hf]
    have hcredit : f.credit = root.tree.credit := by simp [Fringe.credit,hf]
    if empty : siblings = [] then
      let z : Fringe α (h+1) := ⟨f.root,fun r hr => (f.height r hr).trans (Nat.le_succ _)⟩
      exact ⟨z,1,by cases side <;> simp [z,Side.adjoin,Fringe.items,empty],
        le_rfl,fun hh => hh,fun hn => False.elim (hn empty),by change 1+f.credit+3*f.depth ≤ _+_+3*f.depth+4; omega⟩
    else
      let c := childAt side.other siblings empty
      let z := graft side.other root.tree h c.child hle
      let cs := c.before++z.nodes++c.after
      have hl := congrArg List.length c.items
      simp only [List.length_append,List.length_cons] at hl
      obtain ⟨hp,hq⟩ := z.arity
      have size : cs.length = c.before.length+z.nodes.length+c.after.length := by simp [cs,Nat.add_assoc]
      have hsize : cs.length ≤ 4 := by omega
      have pos : cs ≠ [] := List.length_pos_iff.mp (by omega)
      let out := packedRoot cs hsize
      have ⟨hout,high⟩ := packedRoot_cost cs hsize
      have hhigh : h ≤ out.val.depth := high pos
      have hs := congrArg (fun list : List (Tree α h) => (list.map Tree.credit).sum) c.items
      simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons] at hs
      have pcs : (cs.map Tree.credit).sum = (c.before.map Tree.credit).sum+
          (z.nodes.map Tree.credit).sum+(c.after.map Tree.credit).sum := by simp [cs,Nat.add_assoc]
      refine ⟨out.val,z.visits+1,out.property.trans ?_,hdepth ▸ hle.trans hhigh,?_,fun _ => hhigh,?_⟩
      · have hi := congrArg (List.flatMap Tree.items) c.items
        simp only [List.flatMap_append,List.flatMap_cons] at hi
        have he := c.endpoint
        cases side <;> simp_all [cs,Fringe.items,Side.other,Side.adjoin,List.append_assoc,z.items]
      · intro _ hempty
        have hh : ∀ (as : List (Tree α h)) (hh : as.length ≤ 4),
            as ≠ [] → (packedRoot as hh).val.root ≠ none := by
          intro as hh hne
          cases as with
          | nil => contradiction
          | cons a tail => cases tail <;> simp [packedRoot]
        exact hh cs hsize pos hempty
      · have steps := z.visit_count
        have money := z.credit_bound
        change out.val.credit ≤ _ at hout
        omega

end DCH.FingerTree
