module

public import DCH.IntervalTree.CachedCost
public import DCH.IntervalTree.CachedRoot
public import DCH.IntervalTree.SplitBudget
import Mathlib.Tactic

/-! Handle the actual cached-tree overflows. Each event includes both
new pages and the old page, so its canonical and physical lists can
be redistributed. The total level-dependent split price is charged to
the leaf population of the final cached tree. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BTree.Cached
open Cslib.Algorithms.Lean

structure Split where
  below : ℕ
  old : Tree (below+1)
  left : Tree (below+1)
  right : Tree (below+1)

def Split.height (s : Split) := s.below+1

structure Journal (h : ℕ) where
  result : Growth (Tree h)
  splits : List Split

/-- Record each split when returning from the child. The list is in
top-down order. No append or subtree scan is used to record the events. -/
def logged (g : ℕ) (x : ℝ) : (h : ℕ) → Tree h → TimeM ℕ (Journal h)
  | 0,k =>
    let out := grow g x 0 k
    ⟨⟨out.ret,[]⟩,out.time⟩
  | h+1,t =>
    let z := Directory.seek x t.dir []
    let c := logged g x h z.ret.entry.data
    let u := t.repair g z.ret (c.ret.result.map (entry h))
    let events := match u.ret with
      | .one _ => c.ret.splits
      | .two a b => ⟨h,t,a,b⟩::c.ret.splits
    ⟨⟨u.ret,events⟩,z.time+c.time+u.time+10⟩

theorem logged_sim (g : ℕ) (x : ℝ) (h : ℕ) (t : Tree h) :
    (logged g x h t).ret.result = (grow g x h t).ret ∧
      (logged g x h t).time = (grow g x h t).time+2*h := by
  induction h with
  | zero => exact ⟨rfl,by simp [logged]⟩
  | succ h ih =>
    have ⟨rep,work⟩ := ih (Directory.seek x t.dir []).ret.entry.data
    simp only [logged,grow,rep,work]; exact ⟨trivial,by omega⟩

def mass (price : ℕ → ℕ) : (h : ℕ) → Tree h → ℕ
  | 0,_ => price 0
  | h+1,t => price (h+1)+(t.entries.map (fun c => mass price h c.data)).sum

def childMass (price : ℕ → ℕ) {h : ℕ} (cs : List (Child (Tree h))) := (cs.map (fun c => mass price h c.data)).sum
def forestMass (price : ℕ → ℕ) (h : ℕ) (v : Growth (Tree h)) := (v.elems.map (mass price h)).sum

private theorem mass_up (f : ℕ → ℕ) {h : ℕ} (v : Growth (Tree (h+1))) :
    forestMass f (h+1) v = (v.extra+1)*f (h+1) + childMass f (v.elems.flatMap Store.entries) := by
  cases v with
  | one t => simp [forestMass,childMass,Growth.elems,Growth.extra,mass]
  | two l r =>
    simp [forestMass,childMass,Growth.elems,Growth.extra,mass,Nat.add_assoc,two_mul,Nat.add_left_comm]

private theorem mass_replacement (f : ℕ → ℕ) {h} (t : Tree (h+1)) (x : ℝ) (v : Growth (Tree h)) :
    childMass f (t.replacement x (v.map (entry h)))+mass f h (t.dir.page.position x).val.data =
      childMass f t.entries+forestMass f h v := by
  let pos := t.dir.page.position x
  have old : pos.left ++ pos.val :: pos.right = t.entries := t.dir.page.position_eq x
  change childMass f (pos.left++(v.map _).elems++pos.right)+_ = _
  rw [←old]
  simp [childMass,forestMass,Function.comp_def,pos,Nat.add_comm,Nat.add_left_comm]

theorem logged_mass {g min : ℕ} (hg : 2 ≤ g) (x : ℝ) (f : ℕ → ℕ) (leaf : f 0 = 0)
    (h : ℕ) (t : Tree h) (vt : Valid g min h t) :
    let j := (logged g x h t).ret
    mass f h t + (j.splits.map (fun s => f s.height)).sum = forestMass f h j.result := by
  induction h generalizing min with
  | zero => rw [logged,grow]; split_ifs <;> simp [mass,forestMass,Growth.elems,leaf]
  | succ h ih =>
    let z := (Directory.seek x t.dir []).ret
    let j := (logged g x h z.entry.data).ret
    let es := j.result.map (entry h)
    let v := (t.repair g z es).ret
    have hit : z.entry = (t.dir.page.position x).val := (Directory.seek_spec x t.dir []).1.trans
      (t.dir.page.position_lookup x).symm
    have member : z.entry ∈ t.entries := by
      change z.entry ∈ t.dir.page.entries
      rw [←t.dir.page.position_eq x,hit]; exact List.mem_append_right _ List.mem_cons_self
    have vc := (vt.2 _ member).2
    have submass :=  ih _ vc
    change mass f h z.entry.data+ (j.splits.map (fun s => f s.height)).sum = forestMass f h j.result at submass
    have sub : Correct g g h x z.entry.data j.result := (logged_sim g x h _).1 ▸ grow_correct g hg x h g _ vc
    have ⟨kids,order,_⟩ := pageReplacement vt x j.result (hit ▸ sub)
    have widths (c) (hc : c ∈ t.replacement x es) : c.lo ≤ c.hi := by
      have ex := good_extrema (kids c hc); exact (ex.bound _ ex.first).2
    have seq := (Store.repair_spec hg t vt.1 x es order widths).1
    change v.elems.flatMap Store.entries = t.replacement x es at seq
    have top := mass_up f v
    rw [seq] at top
    have p := mass_replacement f t x j.result
    rw [←hit] at p
    change childMass f (t.replacement x es)+_ = _ at p
    change f (h+1)+childMass f t.entries+((match v with
      | .one _ => j.splits | .two a b => (⟨h,t,a,b⟩ : Split)::j.splits).map _).sum = forestMass f (h+1) v
    cases eq : v with
    | one a =>
      rw [eq] at top
      simp only [Growth.extra,Nat.zero_add,Nat.one_mul] at top
      change f (h+1)+childMass f t.entries+(j.splits.map (fun s => f s.height)).sum = _
      omega
    | two a b =>
      rw [eq] at top
      simp only [Growth.extra,one_add_one_eq_two,two_mul] at top
      change f (h+1)+childMass f t.entries+(f (h+1)+(j.splits.map (fun s => f s.height)).sum) = _
      omega

def Root.reserve (q : ℕ → ℕ) : Root → ℕ
  | .empty => 0
  | .live 0 _ => 0
  | .live (_+1) t => childMass q t.entries

private theorem Root.reserve_bound {g} (hg : 2 ≤ g) (c : ℕ) (t : Root) (v : t.Valid g) :
    t.reserve (splitPrice g c) ≤ t.keys.length*(14*c+2) := by
  let f := splitPrice g c
  let r := reserveAt g c
  let unit := 14*c+2
  have subtree (h : ℕ) (b : Tree h) (vb : Cached.Valid g g h b) : mass f h b+r h ≤ (Cached.keys h b).length*unit := by
    induction h with
    | zero => simp [f,r,unit,splitPrice,reserveAt,mass,Cached.keys]
    | succ h ih =>
      have totals (cs : List (Child (Tree h))) (ok : ∀ z ∈ cs, Cached.Valid g g h z.data) :
          childMass f cs + cs.length*r h ≤ (readKeys cs).length*unit := by
        induction cs with
        | nil => simp [childMass,readKeys]
        | cons a cs tail =>
          have hd := ih a.data (ok a (by simp))
          have tl := tail (fun z hz => ok _ (by simp [hz]))
          simp only [childMass,List.map_cons,List.sum_cons,List.length_cons,readKeys,List.flatMap_cons,
            List.length_append,Nat.add_mul,Nat.one_mul] at *; omega
      obtain ⟨vp,cs⟩ := vb
      have funded := (split_reserve hg c h).trans (Nat.mul_le_mul_right (r h) (vp.count ▸ vp.lower))
      change f (h+1)+r (h+1) ≤ b.entries.length*r h at funded
      have kids := totals b.entries (fun z hz => (cs z hz).2)
      change f (h+1)+childMass f b.entries+r (h+1) ≤ (readKeys b.entries).length*unit
      omega
  cases t with
  | empty => simp [Root.reserve,Root.keys]
  | live h t =>
    cases h with
    | zero => exact Nat.zero_le _
    | succ h =>
      have agg (cs : List (Child (Tree h))) (ok : ∀ z ∈ cs, Cached.Valid g g h z.data) :
          childMass f cs ≤ (readKeys cs).length*unit := by
        induction cs with
        | nil => simp [childMass,readKeys]
        | cons a cs tail =>
          have hd := subtree h a.data (ok a (by simp))
          have tl := tail (fun z hz => ok _ (by simp [hz]))
          simp only [childMass,List.map_cons,List.sum_cons,readKeys,List.flatMap_cons,List.length_append,Nat.add_mul] at *
          omega
      exact agg _ (fun z hz => (v.2 _ hz).2)

def Root.splitEvents (g : ℕ) (x : ℝ) : Root → List Split
  | .empty => []
  | .live h t => (logged g x h t).ret.splits

theorem Root.step_reserve {g} (hg : 2 ≤ g) (c : ℕ) (x : ℝ) (t : Root) (v : t.Valid g) :
    t.reserve (splitPrice g c) + ((t.splitEvents g x).map (fun e => splitPrice g c e.height)).sum ≤
      (t.add g x).ret.reserve (splitPrice g c) := by
  let f := splitPrice g c
  cases t with
  | empty => rfl
  | live h t =>
    have massEq := logged_mass hg x f rfl h t v
    dsimp only at massEq
    rw [(logged_sim g x h t).1] at massEq
    change (Root.live h t).reserve f+((logged g x h t).ret.splits.map (fun e => f e.height)).sum ≤
      (Root.finish h (grow g x h t).ret).reserve f
    have old : (Root.live h t).reserve f+f h = mass f h t := by
      cases h <;> simp [Root.reserve,childMass,mass,Nat.add_comm]
    cases eq : (grow g x h t).ret with
    | one a =>
      have newM : (Root.live h a).reserve f+f h = mass f h a := by
        cases h <;> simp [Root.reserve,childMass,mass,Nat.add_comm]
      rw [eq] at massEq; simp only [forestMass,Growth.elems,List.map_singleton,List.sum_singleton] at massEq
      change _ ≤ (Root.live h a).reserve f; omega
    | two a b =>
      rw [eq] at massEq
      change _ ≤ childMass f (Root.pair a b).entries
      simpa [Root.pair,Store.entries,Directory.link,Directory.page,Page.entries,childMass,forestMass,
        Growth.elems] using (show (Root.live h t).reserve f+_ ≤ forestMass f h (.two a b) by omega)

def Root.history (g : ℕ) : List ℝ → List Split
  | [] => []
  | x::xs => ((Root.run g xs).ret.splitEvents g x)++Root.history g xs

theorem Root.split_budget {g} (hg : 2 ≤ g) (c : ℕ) (xs : List ℝ) :
    ((Root.history g xs).map (fun e => splitPrice g c e.height)).sum ≤ (Root.run g xs).ret.keys.length*(14*c+2) := by
  apply le_trans _ (Root.reserve_bound hg c _ (Root.run_correct hg xs).1)
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have step := Root.step_reserve hg c x _ (Root.run_correct hg xs).1
    simp only [Root.history,List.map_append,List.sum_append]
    change _ ≤ (Root.add g x (Root.run g xs).ret).ret.reserve _
    omega

end DCH.IntervalTree.BTree.Cached
