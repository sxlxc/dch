module

public import DCH.Parametric.SymbolicTrees
public import DCH.Parametric.TicketRegistry

/-! Read-support and stability of symbolic split relocation and bucket
placement, including intrusive-list cleanup and the secondary heaps. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.Support
open Parametric Cslib.Algorithms.Lean
open scoped Classical
variable {H : Type} {D : ℕ→ℕ} {S : Set Point} {K : Set ℕ} {old new_ : Point→ℕ} {point next : ℕ→Point}

def bounds (S : Set Point) (b : Bounds) := ∀ i,leaf S (b i).1 ∧ leaf S (b i).2

def mutable (S : Set Point) (K : Set ℕ) (s : Mutable H) := state S s.tree ∧ BucketMemory.Allocated K s.db.links ∧ bounds S s.bounds

theorem empty_scope (hp : VerticalHeap H D) (S : Set Point) (K : Set ℕ) : mutable S K (empty hp) :=
  ⟨⟨trivial,fun _ => ⟨trivial,trivial⟩⟩,.empty K,fun _ => ⟨trivial,trivial⟩⟩

theorem setHomes_eq (ex : ∀ p∈S,old p=new_ p) (b : Bounds) (bound : bounds S b) (e : Event)
    (good : event S e) (s : Registry.State) (v : BucketMemory.Allocated K s) (xs : List ℕ) :
    setHomes old b e s xs=setHomes new_ b e s xs ∧ BucketMemory.Allocated K (setHomes old b e s xs).ret.data := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,v⟩
  | cons i xs ih =>
    have dest : e.dest old (b i).1 (b i).2=e.dest new_ (b i).1 (b i).2 := by
      simp only [Event.dest,side_eq ex (bound i).1 (bound i).2 good.1 good.2]
    let first := Registry.edit .canonical s i (some (e.dest old (b i).1 (b i).2).ret)
    have h := ih first.ret (v.home i _)
    refine ⟨?_,h.2⟩
    dsimp only [first] at h
    simp only [setHomes,←dest,h.1]

theorem split_eq (hp : VerticalHeap H D) (ex : ∀ p∈S,old p=new_ p) (dec : ∀ i∈K,point i=next i)
    (b : Bounds) (bound : bounds S b) (e : Event) (good : event S e) (s : BucketMemory.State H) (v : BucketMemory.Allocated K s.links) :
    split hp point old b s e=split hp next new_ b s e ∧ BucketMemory.Allocated K (split hp point old b s e).ret.data.links := by
  let xs := (Incidence.enumerate s.links.canonical e.old).ret
  have r := setHomes_eq ex b bound e good s.links v xs
  have moved : splitHomes old b e s.links=splitHomes new_ b e s.links := by
    dsimp only [xs] at r
    simp only [splitHomes,r.1]
  let core := {s with links := (splitHomes old b e s.links).ret.data}
  have cleared := BucketMemory.Allocated.cleaning hp (s:=core) r.2 e.old dec
  refine ⟨?_,cleared.2⟩
  have c := cleared.1;dsimp only [core] at c
  simp only [split,←moved,c]

theorem splits_eq (hp : VerticalHeap H D) (ex : ∀ p∈S,old p=new_ p) (dec : ∀ i∈K,point i=next i)
    (b : Bounds) (bound : bounds S b) (s : BucketMemory.State H) (v : BucketMemory.Allocated K s.links)
    (es : List Event) (good : all (event S) es) : splits hp point old b s es=splits hp next new_ b s es ∧
      BucketMemory.Allocated K (splits hp point old b s es).ret.data.links := by
  induction es with
  | nil => exact ⟨rfl,v⟩
  | cons e es ih =>
    have ⟨same,valid⟩ := ih (fun a m => good a (List.mem_cons_of_mem _ m))
    have ⟨one,post⟩ := split_eq hp ex dec b bound e (good e List.mem_cons_self) _ valid
    exact ⟨by simp only [splits,←same,one],post⟩

theorem insertion (hp : VerticalHeap H D) (ex : ∀ p∈S,old p=new_ p) (dec : ∀ i∈K,point i=next i)
    (g : ℕ) (s : Mutable H) (v : mutable S K s) (x : Leaf) (hx : leaf S x) :
    insertKey hp point old g s x=insertKey hp next new_ g s x ∧ mutable S K (insertKey hp point old g s x).ret.data := by
  obtain ⟨tree,ok,es⟩ := put_key ex g x hx s.tree v.1
  obtain ⟨one,kept⟩ := splits_eq hp ex dec s.bounds v.2.2 s.db v.2.1 _ es
  exact ⟨by simp only [insertKey,←tree,one],ok,kept,v.2.2⟩

theorem shared_eq {α : Type*} {P : α→Prop} (ex : ∀ p∈S,old p=new_ p) (a b : Leaf) (ha : leaf S a) (hb : leaf S b)
    (d : Page α) (ok : page S P d) : Page.shared old a b d=Page.shared new_ a b d ∧
      ∀ t∈(Page.shared old a b d).ret.1,item S P t := by
  induction d with
  | tip e => exact ⟨rfl,fun _ m => Option.some.inj m ▸ ok⟩
  | fork l h x y u v iu iv =>
    obtain ⟨_,_,hx,hy,hu,hv⟩ := ok
    have eq := side_eq ex ha hb hx hy
    have left := iu hu;have right := iv hv
    cases k : (side old a b x y).ret.1 <;> simp only [Page.shared,←eq,k]
    · exact ⟨by rw [left.1],left.2⟩
    · exact ⟨by rw [right.1],right.2⟩
    · exact ⟨trivial,by intro _ m;contradiction⟩

theorem locate_eq (ex : ∀ p∈S,old p=new_ p) (a b : Leaf) (ha : leaf S a) (hb : leaf S b)
    (h : ℕ) (t : Tree h) (ok : tree S h t) : locate old a b h t=locate new_ a b h t := by
  induction h with
  | zero => rfl
  | succ h ih =>
    obtain ⟨eq,entry⟩ := shared_eq ex a b ha hb t.2.dir ok
    cases found : (Page.shared old a b t.2.dir).ret.1 with
    | none => simp only [locate,←eq,found]
    | some r => simp only [locate,←eq,found,ih _ (entry _ found).1]

theorem location_eq (ex : ∀ p∈S,old p=new_ p) (s : Mutable H) (ok : state S s.tree)
    (a b : Leaf) (ha : leaf S a) (hb : leaf S b) : location old s a b=location new_ s a b := by
  cases rt : s.tree.root with
  | empty => simp only [location,rt]
  | live h t =>
    have tree := ok.1;rw [rt] at tree
    simp only [location,rt,locate_eq ex a b ha hb h t tree]

end DCH.IntervalTree.Sentinels.Symbolic.Support
