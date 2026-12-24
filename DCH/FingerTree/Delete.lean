module

public import DCH.FingerTree.Update
import Mathlib.Tactic

/-! Deletion and underflow in a leaf-oriented (2,4)-tree. The sibling group
of an underfull node contains at most four nodes. Repartitioning that group
reuses its child subtrees. Only a group with three surviving children
propagates to the next ancestor. -/

@[expose] public section
namespace DCH.FingerTree
variable {α : Type*} {h : ℕ}

def Tree.children (v : Tree α (h+1)) : List (Tree α h) := v.val

set_option maxRecDepth 768

def Packed (α : Type*) {h} (k : ℕ) (cs : List (Tree α h)) :=
  {nodes : List (Tree α (h+1)) // nodes.length = k ∧ nodes.flatMap Tree.children = cs ∧
    (nodes.map Tree.credit).sum ≤ (cs.map Tree.credit).sum+2*k}

theorem portion (k n : ℕ) (hl : 2*(k+1) ≤ n) (hr : n ≤ 4*(k+1)) :
    let a := min 4 (n-2*k)
    2 ≤ a ∧ a ≤ 4 ∧ a ≤ n ∧ 2*k ≤ n-a ∧ n-a ≤ 4*k := by dsimp; omega

theorem credit_le_two (n : ℕ) : degreeCredit n ≤ 2 := by
  unfold degreeCredit
  split <;> (try split) <;> omega

def prependPack (k a : ℕ) (cs : List (Tree α h)) (ha : 2 ≤ a ∧ a ≤ 4 ∧ a ≤ cs.length)
    (r : Packed α k (cs.drop a)) : Packed α (k+1) cs := by
  have htake : (cs.take a).length = a := by simp [Nat.min_eq_left ha.2.2]
  let v := Tree.node (cs.take a) (by rw [htake]; exact ⟨ha.1,ha.2.1⟩)
  refine ⟨v :: r.val,by simp [r.property.1],?_,?_⟩
  · change cs.take a ++ r.val.flatMap Tree.children = cs
    rw [r.property.2.1,List.take_append_drop]
  · have hs : ((cs.take a).map Tree.credit).sum + ((cs.drop a).map Tree.credit).sum =
          (cs.map Tree.credit).sum := by rw [← List.sum_append,← List.map_append,List.take_append_drop]
    have hv : v.credit ≤ 2+((cs.take a).map Tree.credit).sum :=
      Nat.add_le_add_right (credit_le_two _) _
    have := r.property.2.2
    simp only [List.map_cons,List.sum_cons]
    omega

/-- The remaining length is carried through recursion; inspecting it never
rescans the unprocessed tail. Each pack step takes and drops at most four. -/
def packKnown (k n : ℕ) (cs : List (Tree α h)) (hn : cs.length = n)
    (hl : 2*k ≤ n) (hr : n ≤ 4*k) : Packed α k cs :=
  match k with
  | 0 => ⟨[],by have he : cs = [] := List.length_eq_zero_iff.mp (by omega); simp [he]⟩
  | k+1 =>
    let a := min 4 (n-2*k)
    have ha := portion k n hl hr
    prependPack k a cs ⟨ha.1,ha.2.1,hn ▸ ha.2.2.1⟩
      (packKnown k (n-a) (cs.drop a) (by simp [hn]) ha.2.2.2.1 ha.2.2.2.2)

/-- Repartition a group of child pointers into `k` legal nodes. -/
def pack (k : ℕ) (cs : List (Tree α h)) (hl : 2*k ≤ cs.length) (hr : cs.length ≤ 4*k) :
    Packed α k cs := packKnown k cs.length cs rfl hl hr

theorem forestItems (nodes : List (Tree α (h+1))) :
    (nodes.flatMap Tree.children).flatMap Tree.items = nodes.flatMap Tree.items := by
  induction nodes with
  | nil => rfl
  | cons v vs ih => simp only [List.flatMap_cons,List.flatMap_append,ih]; rfl

theorem forestCredit (nodes : List (Tree α (h+1))) :
    ((nodes.flatMap Tree.children).map Tree.credit).sum ≤ (nodes.map Tree.credit).sum := by
  induction nodes with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    change (List.map Tree.credit v.val).sum + _ ≤ (degreeCredit _ + (List.map Tree.credit v.val).sum) + _
    omega

theorem forestSize (nodes : List (Tree α (h+1))) :
    2*nodes.length ≤ (nodes.flatMap Tree.children).length ∧
      (nodes.flatMap Tree.children).length ≤ 4*nodes.length := by
  induction nodes with
  | nil => simp
  | cons v vs ih =>
    have hv : 2 ≤ v.children.length ∧ v.children.length ≤ 4 := v.property
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    omega

def RepairResult {h : ℕ} (p : Path α (h+1)) (child : Tree α h) :=
  {r : Cursor α × ℕ // r.1.items = p.fill child.items ∧
    r.2 + r.1.credit ≤ p.credit + child.credit + 11}

def repairStep {h : ℕ} (l r : List (Tree α (h+1)))
    (hs : 1 ≤ l.length+r.length ∧ l.length+r.length ≤ 3) (out : Path α (h+2))
    (child : Tree α h) (next : ∀ merged : Tree α (h+1), RepairResult out merged) :
    RepairResult (.up l r hs out) child :=
  let cs := l.flatMap Tree.children ++ [child] ++ r.flatMap Tree.children
  have hlen : cs.length = (l.flatMap Tree.children).length+1+(r.flatMap Tree.children).length := by
    simp [cs]; omega
  have hl := forestSize l
  have hr := forestSize r
  have hsmall : 3 ≤ cs.length ∧ cs.length ≤ 13 := by omega
  have hc : cs.flatMap Tree.items = l.flatMap Tree.items ++ child.items ++ r.flatMap Tree.items := by
    simp [cs,forestItems,List.append_assoc]
  have hpc : (cs.map Tree.credit).sum ≤ (l.map Tree.credit).sum + child.credit + (r.map Tree.credit).sum := by
    have := forestCredit l
    have := forestCredit r
    simp [cs]
    omega
  if three : cs.length = 3 then
    let merged := Tree.node cs (by simp [three])
    let z := next merged
    ⟨(z.val.1,z.val.2+1),by
      refine ⟨z.property.1.trans ?_,?_⟩
      · change out.fill (cs.flatMap Tree.items) = _
        rw [hc]; rfl
      · have hd : l.length+r.length+1 = 2 := by omega
        have hm : merged.credit = (cs.map Tree.credit).sum := by
          change degreeCredit cs.length + _ = _
          rw [three]; exact Nat.zero_add _
        have hp := z.property.2
        simp only [Path.credit,hd]
        change _ ≤ 1 + _ + _ + _ + _ + 11
        omega⟩
  else
    let k := max 2 ((cs.length+3)/4)
    have hk : 2 ≤ k ∧ k ≤ 4 ∧ 2*k ≤ cs.length ∧ cs.length ≤ 4*k := by dsimp [k]; omega
    let ns := pack k cs hk.2.2.1 hk.2.2.2
    let v := Tree.node ns.val (by rw [ns.property.1]; exact ⟨hk.1,hk.2.1⟩)
    ⟨(⟨h+2,v,out⟩,1),by
      refine ⟨?_,?_⟩
      · change out.fill (ns.val.flatMap Tree.items) = _
        rw [← forestItems,ns.property.2.1,hc]; rfl
      · have hp := ns.property.2.2
        have hd : degreeCredit ns.val.length ≤ 2 := by
          unfold degreeCredit; split <;> (try split) <;> omega
        change 1+(out.credit+(degreeCredit ns.val.length+(ns.val.map Tree.credit).sum)) ≤ _
        simp only [Path.credit]
        omega⟩

/-- One orphan child remains after a two-child node lost its other child.
Repair that hole or reduce the root height. -/
def repair {h : ℕ} (p : Path α (h+1)) (child : Tree α h) : RepairResult p child :=
  match p with
  | .top => ⟨(⟨h,child,.top⟩,1),rfl,by simp [Cursor.credit,Path.credit]; omega⟩
  | .up l r hs out => repairStep l r hs out child (fun merged => repair out merged)

def remainingItems (r : Option (Cursor α)) : List α := r.elim [] Cursor.items
def remainingCredit (r : Option (Cursor α)) : ℕ := r.elim 0 Cursor.credit

/-- Remove the focused leaf. An empty tree is returned exactly when every
element has been removed. -/
def delete (p : Path α 0) :
    {z : Option (Cursor α) × ℕ //
      remainingItems z.1 = p.fill [] ∧ z.2 + remainingCredit z.1 ≤ p.credit+12} :=
  match p with
  | .top => ⟨(none,1),rfl,by change 1 + 0 ≤ 0 + 12; decide⟩
  | .up l r hs out =>
    let cs := l++r
    have hn : cs.length = l.length+r.length := List.length_append
    have hc : cs.flatMap Tree.items = l.flatMap Tree.items ++ [] ++ r.flatMap Tree.items := by
      simp [cs]
    have hp : (cs.map Tree.credit).sum = (l.map Tree.credit).sum+(r.map Tree.credit).sum := by
      simp [cs]
    if under : cs.length = 1 then
      let c := cs[0]'(by omega)
      have hsingle : cs = [c] := by
        apply List.ext_getElem
        · simp [under]
        · intro i hi _
          have : i = 0 := by omega
          subst i
          rfl
      let z := repair out c
      ⟨(some z.val.1,z.val.2+1),by
        refine ⟨z.property.1.trans ?_,?_⟩
        · have hci : cs.flatMap Tree.items = c.items := by
            conv_lhs => rw [hsingle]
            simp
          rw [← hci,hc]; rfl
        · have hci : c.credit = (cs.map Tree.credit).sum := by
            conv_rhs => rw [hsingle]
            simp
          have := z.property.2
          change z.val.2 + 1 + z.val.1.credit ≤ _
          simp only [Path.credit]
          omega⟩
    else
      let v := Tree.node cs (by omega)
      ⟨(some ⟨1,v,out⟩,1),by
        refine ⟨?_,?_⟩
        · change out.fill (cs.flatMap Tree.items) = _
          rw [hc]; rfl
        · have hd := credit_le_two cs.length
          change 1+(out.credit + (degreeCredit cs.length+(cs.map Tree.credit).sum)) ≤ _
          simp only [Path.credit]
          omega⟩

/-- Either neighbor direction uses the same overflow potential. -/
def insertLeft (p : Path α 0) (x y : α) : Cursor α × ℕ := grow p (.leaf y) (.leaf x)

theorem insertLeft_spec (p : Path α 0) (x y : α) :
    (insertLeft p x y).1.items = p.fill [y,x] ∧
    (insertLeft p x y).2 + (insertLeft p x y).1.credit ≤ (Cursor.mk 0 (.leaf x) p).credit+3 := by
  simpa [insertLeft,Cursor.credit,Tree.credit,Tree.items,Tree.leaf] using grow_spec p (.leaf y) (.leaf x)

end DCH.FingerTree
