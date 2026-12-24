module

public import DCH.Columns.TreeSlot
import all Batteries.Recycling.RBTree.Basic
import Mathlib.Tactic

/-! Identify key search, slot installation and bottom-up repair with the
red-black insertion used in the costed column and upper-chain trees. -/
@[expose] public section
noncomputable section
namespace DCH.Columns.TreeMachine
open RBTree RBNode RBColor PointerMachine
open scoped Classical

def contents (read : Word → α) (t : Tree) := t.map (fun v => read v.data)

theorem map_balance₁ (f : α → β) (a : RBNode α) (x : α) (b : RBNode α) :
    (balance1 a x b).map f=balance1 (a.map f) (f x) (b.map f) := by
  cases a with
  | nil => rfl
  | node c l z r =>
    cases c with
    | black => rfl
    | red =>
      cases l with
      | nil => cases r with | nil => rfl | node c _ _ _ => cases c <;> rfl
      | node c _ _ _ =>
        cases c with
        | red => rfl
        | black => cases r with | nil => rfl | node c _ _ _ => cases c <;> rfl

theorem map_balance₂ (f : α → β) (a : RBNode α) (x : α) (b : RBNode α) :
    (balance2 a x b).map f=balance2 (a.map f) (f x) (b.map f) := by
  cases b with
  | nil => rfl
  | node c l z r =>
    cases c with
    | black => rfl
    | red =>
      cases r with
      | nil => cases l with | nil => rfl | node c _ _ _ => cases c <;> rfl
      | node c _ _ _ =>
        cases c with
        | red => rfl
        | black => cases l with | nil => rfl | node c _ _ _ => cases c <;> rfl

def Crumb.restoreData (f : Crumb) (read : Word → α) (t : RBNode α) : RBNode α :=
  let sib := contents read f.sibling
  let v := read f.parent.data
  match f.dir,f.color with
  | false,red => .node red t v sib
  | true,red => .node red sib v t
  | false,black => balance1 t v sib
  | true,black => balance2 sib v t

theorem Crumb.contents_repair (f : Crumb) (read : Word → α) (t : Tree) :
    contents read (f.repair t)=f.restoreData read (contents read t) := by
  obtain ⟨dir,c,v,sib⟩ := f
  cases dir <;> cases c <;> first | rfl | exact map_balance₁ .. | exact map_balance₂ ..

def recoverData (read : Word → α) (fs : List Crumb) (u : RBNode α) :=
  fs.foldl (fun t f => f.restoreData read t) u

theorem contents_recover (read : Word → α) (fs : List Crumb) (t : Tree) :
    contents read (recover fs t)=recoverData read fs (contents read t) := by
  induction fs generalizing t with
  | nil => rfl
  | cons f fs ih => rw [recover,ih,f.contents_repair];rfl

theorem insertion_path {β : Type} [LinearOrder β] (read : Word → α) (key : α → β) (p : Entry) (t : Tree) (fs : List Crumb) :
    let z := locate (key ∘ read) (key (read p.data)) t fs
    contents read (recover z.2 (placed p z.1)) =
      recoverData read fs ((contents read t).ins (compareOn key) (read p.data)) := by
  induction t generalizing fs with
  | nil => exact contents_recover _ _ _
  | node c l v r il ir =>
    dsimp only
    rw [locate]
    let x := key (read p.data)
    let y := key (read v.data)
    by_cases eq : x=y
    · rw [ite_eq_left (show key (read p.data)=(key ∘ read) v.data from eq),contents_recover]
      have cmp : compareOn key (read p.data) (read v.data)=.eq := compare_eq_iff_eq.mpr eq
      cases c <;> simp [contents,placed,RBNode.map,ins,cmp]
    · rw [ite_eq_right (show key (read p.data)≠(key ∘ read) v.data from eq)]
      by_cases lt : x<y
      · rw [ite_eq_left (show key (read p.data)<(key ∘ read) v.data from lt),il]
        have cmp : compareOn key (read p.data) (read v.data)=.lt := compare_lt_iff_lt.mpr lt
        cases c <;> simp [recoverData,Crumb.restoreData,contents,RBNode.map,ins,cmp]
      · rw [ite_eq_right (show ¬ key (read p.data)<(key ∘ read) v.data from lt),ir]
        have cmp : compareOn key (read p.data) (read v.data)=.gt := compare_gt_iff_gt.mpr (lt_of_le_of_ne (le_of_not_gt lt) (Ne.symm eq))
        cases c <;> simp [recoverData,Crumb.restoreData,contents,RBNode.map,ins,cmp]

theorem placed_names (t : Tree) (p : Entry) : names (placed p t) ⊆ insert p.addr (names t) := by
  cases t <;> simp [placed,names]

end DCH.Columns.TreeMachine
