module

public import DCH.Columns.TreeEraseSlot
public import DCH.Columns.TreeInsertModel
import all Batteries.Recycling.RBTree.Basic
import Mathlib.Tactic

/-! Relate physical underflow repairs and the addressed search zipper to
the ordinary red-black deletion used by the incremental hull index. -/
@[expose] public section
noncomputable section
namespace DCH.Columns.TreeMachine
open RBTree RBNode RBColor PointerMachine
open scoped Classical

theorem map_setRed (f : α → β) (t : RBNode α) : t.setRed.map f=(t.map f).setRed := by cases t <;> rfl

theorem map_balLeft (f : α → β) (a : RBNode α) (x : α) (b : RBNode α) :
    (balLeft a x b).map f=balLeft (a.map f) (f x) (b.map f) := by
  cases a <;> (try cases ‹RBColor›) <;> (try rfl) <;>
    cases b with
    | nil => rfl
    | node d l y r =>
      cases d with
      | black => exact map_balance₂ ..
      | red =>
        cases l with
        | nil => rfl
        | node e ll z rr => cases e <;> simp only [balLeft,map,map_balance₂,map_setRed]

theorem map_balRight (f : α → β) (a : RBNode α) (x : α) (b : RBNode α) :
    (balRight a x b).map f=balRight (a.map f) (f x) (b.map f) := by
  cases b <;> (try cases ‹RBColor›) <;> (try rfl) <;>
    cases a with
    | nil => rfl
    | node d l y r =>
      cases d with
      | black => exact map_balance₁ ..
      | red =>
        cases r with
        | nil => rfl
        | node e ll z rr => cases e <;> simp only [balRight,map,map_balance₁,map_setRed]

theorem map_append (f : α → β) (a b : RBNode α) :
    (a.append b).map f=(a.map f).append (b.map f) := by
  induction a,b using RBNode.append.induct <;>
    (conv_lhs => rw [RBNode.append.eq_def]) <;>
    (conv_rhs => simp only [map]; rw [RBNode.append.eq_def]) <;>
    simp_all only [map,map_balLeft] <;> try grind [map,map_balLeft]
  all_goals
    rename_i a x b c y d h ih
    rw [←ih]
    cases e : b.append c with
    | nil => rfl
    | node col l v r => cases col with | black => rfl | red => exact False.elim (h _ _ _ e)

def Crumb.repairDeletion (f : Crumb) (read : Word → α) (was : RBColor) (t : RBNode α) : RBNode α :=
  let sib := contents read f.sibling
  let v := read f.parent.data
  match f.dir,was with
  | false,red => .node red t v sib
  | true,red => .node red sib v t
  | false,black => balLeft t v sib
  | true,black => balRight sib v t

theorem Crumb.contents_shrink (f : Crumb) (read : Word → α) (was : RBColor) (t : Tree) :
    contents read (f.shrink was t)=f.repairDeletion read was (contents read t) := by
  obtain ⟨dir,c,v,sib⟩ := f
  cases dir <;> cases was <;> first | rfl | exact map_balLeft .. | exact map_balRight ..

def eraseRecoverData (read : Word → α) : List Crumb → RBColor → RBNode α → RBNode α
  | [],_,t => t
  | f::fs,was,t => eraseRecoverData read fs f.color (f.repairDeletion read was t)

theorem contents_eraseRecover (read : Word → α) (fs : List Crumb) (was : RBColor) (t : Tree) :
    contents read (eraseRecover fs was t)=eraseRecoverData read fs was (contents read t) := by
  induction fs generalizing t was with
  | nil => rfl
  | cons f fs ih => rw [eraseRecover,ih,f.contents_shrink,eraseRecoverData]

theorem erase_path (read : Word → α) (key : α → ℝ) (k : ℝ) (t : Tree) (fs : List Crumb) :
    let z := locate (key ∘ read) k t fs
    contents read (eraseRecover z.2 z.1.isBlack (withoutRoot z.1)) =
      eraseRecoverData read fs t.isBlack ((contents read t).del (fun a => compare k (key a))) := by
  induction t generalizing fs with
  | nil => exact contents_eraseRecover _ _ _ _
  | node c l v r il ir =>
    dsimp only
    rw [locate]
    have color (a : Tree) : (contents read a).isBlack=a.isBlack := by cases a <;> rfl
    by_cases eq : k=(key ∘ read) v.data
    · rw [ite_eq_left eq,contents_eraseRecover]
      have cmp : compare k (key (read v.data))=.eq := compare_eq_iff_eq.mpr eq
      simp only [contents,withoutRoot,map,map_append,RBNode.del,cmp,isBlack]
    · rw [ite_eq_right eq]
      by_cases lt : k<(key ∘ read) v.data
      · rw [ite_eq_left lt,il]
        have cmp : compare k (key (read v.data))=.lt := compare_lt_iff_lt.mpr lt
        change eraseRecoverData read (_::fs) _ _ = eraseRecoverData read fs _ ((.node c (contents read l) _ (contents read r) : RBNode α).del _)
        simp only [RBNode.del,cmp,color]
        cases l.isBlack <;> rfl
      · rw [ite_eq_right lt,ir]
        have cmp : compare k (key (read v.data))=.gt := compare_gt_iff_gt.mpr (lt_of_le_of_ne (le_of_not_gt lt) (Ne.symm eq))
        change eraseRecoverData read (_::fs) _ _ = eraseRecoverData read fs _ ((.node c (contents read l) _ (contents read r) : RBNode α).del _)
        simp only [RBNode.del,cmp,color]
        cases r.isBlack <;> rfl

end DCH.Columns.TreeMachine
