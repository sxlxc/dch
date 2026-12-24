module

public import DCH.Parametric.SymbolicScope

/-! Finite support for a whole symbolic report transaction. New tickets
cannot affect any branch, even in split redistributions and density
repairs of dormant residents. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.Support
open Parametric Cslib.Algorithms.Lean
open scoped Classical
variable {H : Type} {D : ℕ→ℕ} {S : Set Point} {K : Set ℕ}
  {old new_ : Point→ℕ} {point next : ℕ→Point} {tag tag' : Point→ℕ}

def place (S : Set Point) (p : Placement) := leaf S p.lo ∧ leaf S p.hi
def target (S : Set Point) (p : Target) := leaf S p.chunk.1 ∧ leaf S p.chunk.2 ∧ place S p.placement
def arc (S : Set Point) (a : Arc) := a.point∈S ∧ leaf S a.lo ∧ leaf S a.hi
def report (S : Set Point) (r : Report) := leaf S r.lo ∧ leaf S r.hi ∧ all (arc S) r.arcs

theorem adjustment (hp : VerticalHeap H D) (ex : ∀ p∈S,old p=new_ p) (dec : ∀ i∈K,point i=next i)
    (t : State) (ts : state S t) (s : BucketMemory.State H) (v : BucketMemory.Allocated K s.links)
    (i : ℕ) (hit : i∈K) (d : Option Placement) (ok : ∀ p∈d,place S p) :
    adjust hp point old t s i d=adjust hp next new_ t s i d ∧ BucketMemory.Allocated K (adjust hp point old t s i d).ret.data.links := by
  cases d with
  | none => exact ⟨rfl,v⟩
  | some z =>
    have ⟨lo,hi⟩ := ok z rfl
    cases own : s.links.actual.owner i with
    | none => exact ⟨by simp only [adjust,own,BucketMemory.place_congr hp s i _ (dec i hit)],by simpa only [adjust,own] using v.place hp point i hit (some z.node)⟩
    | some u =>
      have ⟨l,r⟩ := ts.2 u
      have fits : (t.extents u).fits old z.lo z.hi=(t.extents u).fits new_ z.lo z.hi := by
        simp only [Site.fits,compare_eq ex (a:=.key z.lo.atom) (b:=.key (t.extents u).lo.atom) (leaf_atom lo) (leaf_atom l),
          compare_eq ex (a:=.key (t.extents u).hi.atom) (b:=.key z.hi.atom) (leaf_atom r) (leaf_atom hi)]
      by_cases keep : ((t.extents u).fits old z.lo z.hi).ret=true
      · simp only [adjust,own,←fits,keep,ite_true];exact ⟨trivial,v⟩
      · simp only [adjust,own,←fits,keep]
        have cut := BucketMemory.erase_congr hp s i (dec i hit)
        exact ⟨by rw [←cut,BucketMemory.place_congr hp _ i _ (dec i hit)],(v.remove hp point i hit).place hp point i hit _⟩

theorem write_eq (hp : VerticalHeap H D) (ex : ∀ p∈S,old p=new_ p) (dec : ∀ i∈K,point i=next i)
    (s : Mutable H) (v : mutable S K s) (i : ℕ) (hit : i∈K) (d : Option Target) (ok : ∀ x∈d,target S x) :
    write hp point old s i d=write hp next new_ s i d ∧ mutable S K (write hp point old s i d).ret.data := by
  let a := adjust hp point old s.tree s.db i (d.map Target.placement)
  have ⟨moved,valid⟩ := adjustment hp ex dec s.tree v.1 s.db v.2.1 i hit (d.map Target.placement)
    (fun z hz => by
      cases d with
      | none => contradiction
      | some e => obtain rfl := Option.some.inj hz;exact (ok e rfl).2.2)
  let mid := BucketMemory.editHome a.ret.data i ((d.map Target.placement).map Placement.node)
  have scope_ : BucketMemory.Allocated K mid.ret.links := valid.home i _
  have ⟨last,final_⟩ := scope_.tidying hp (s.db.links.actual.owner i) dec
  refine ⟨?_,v.1,final_,?_⟩
  · dsimp only [mid,a] at last
    simp only [write,←moved,last]
  · intro k
    change leaf S ((if k=i then d.elim (.zero,.zero) Target.chunk else s.bounds k).1) ∧
      leaf S ((if k=i then d.elim (.zero,.zero) Target.chunk else s.bounds k).2)
    by_cases eq : k=i
    · rw [ite_eq_left eq]
      cases d with
      | none => exact ⟨trivial,trivial⟩
      | some t => exact ⟨(ok t rfl).1,(ok t rfl).2.1⟩
    · rw [ite_eq_right eq];exact v.2.2 k

theorem walk_eq {α β : Type*} {F G : α→β→Run α} {V : α→Prop} {P : β→Prop}
    (step : ∀ s,V s → ∀ x,P x → F s x=G s x ∧ V (F s x).ret.data) (s : α) (valid : V s)
    (xs : List β) (cert : all P xs) : walk F s xs=walk G s xs ∧ V (walk F s xs).ret.data := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,valid⟩
  | cons x xs ih =>
    have ⟨eq,ok⟩ := step s valid x (cert x List.mem_cons_self)
    have ⟨eq',v'⟩ := ih _ ok (fun a m => cert a (List.mem_cons_of_mem _ m))
    exact ⟨by simp only [walk,←eq,eq'],v'⟩

theorem chunk_eq (hp : VerticalHeap H D) (ex : ∀ p∈S,old p=new_ p) (dec : ∀ i∈K,point i=next i)
    (names : ∀ p∈S,tag p=tag' p ∧ tag p∈K) (s : Mutable H) (v : mutable S K s) (r : Report) (rr : report S r) :
    writeChunk hp point old tag s r=writeChunk hp next new_ tag' s r ∧ mutable S K (writeChunk hp point old tag s r).ret.data := by
  let loc := location old s r.lo r.hi
  have ge := location_eq ex s v.1 r.lo r.hi rr.1 rr.2.1
  cases atU : loc.ret.data with
  | none =>
    dsimp only [loc] at atU
    simp only [writeChunk,←ge,atU];exact ⟨trivial,v⟩
  | some u =>
    have edits : blockEdits tag r u=blockEdits tag' r u := by
      apply List.map_congr_left;intro a m;rw [(names a.point (rr.2.2 a m).1).1]
    have eq := walk_eq (F:=fun z (e : Edit) => write hp point old z e.1 e.2) (G:=fun z e => write hp next new_ z e.1 e.2)
      (V:=mutable S K) (P:=fun e => e.1∈K ∧ ∀ t∈e.2,target S t)
      (fun z vz e ve => write_eq hp ex dec z vz e.1 ve.1 e.2 ve.2) s v (blockEdits tag r u)
      (fun e m => by
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp m
        have ⟨inside,l,h⟩ := rr.2.2 a ha
        exact ⟨(names a.point inside).2,fun t mem => Option.some.inj mem ▸ ⟨rr.1,rr.2.1,l,h⟩⟩)
    dsimp only [loc] at atU
    change writeAll hp point old s (blockEdits tag r u)=writeAll hp next new_ s (blockEdits tag r u) ∧ _ at eq
    simp only [writeChunk,←ge,atU,←edits]
    exact ⟨by rw [eq.1],eq.2⟩

theorem transaction (hp : VerticalHeap H D) (ex : ∀ p∈S,old p=new_ p) (dec : ∀ i∈K,point i=next i)
    (names : ∀ p∈S,tag p=tag' p ∧ tag p∈K) (g : ℕ) (s : Mutable H) (v : mutable S K s)
    (ids : List ℕ) (inside : all (·∈K) ids) (rs : List Report) (good : all (report S) rs) :
    transact hp point old tag g s ids rs=transact hp next new_ tag' g s ids rs ∧
      mutable S K (transact hp point old tag g s ids rs).ret.data := by
  have a := walk_eq (fun z vz x hx => insertion hp ex dec g z vz x hx) s v (endpoints rs) (fun x m => by
    obtain ⟨r,hr,m⟩ := List.mem_flatMap.mp m
    rcases List.mem_cons.mp m with rfl|m
    · exact (good _ hr).1
    · obtain rfl := List.mem_singleton.mp m;exact (good _ hr).2.1)
  change keys hp point old g s (endpoints rs)=keys hp next new_ g s (endpoints rs) ∧ _ at a
  let mid := (keys hp point old g s (endpoints rs)).ret.data
  have b := walk_eq (F:=fun z (e : Edit) => write hp point old z e.1 e.2) (G:=fun z e => write hp next new_ z e.1 e.2)
    (V:=mutable S K) (P:=fun e => e.1∈K ∧ ∀ t∈e.2,target S t)
    (fun z vz e ve => write_eq hp ex dec z vz e.1 ve.1 e.2 ve.2) mid a.2 (retired ids)
    (fun e m => by obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m;exact ⟨inside i hi,by intro _ h;contradiction⟩)
  change writeAll hp point old mid (retired ids)=writeAll hp next new_ mid (retired ids) ∧ _ at b
  have c := walk_eq (fun z vz x hx => chunk_eq hp ex dec names z vz x hx) _ b.2 rs good
  change walk (writeChunk hp point old tag) (writeAll hp point old mid (retired ids)).ret.data rs =
    walk (writeChunk hp next new_ tag') (writeAll hp point old mid (retired ids)).ret.data rs ∧ _ at c
  dsimp only [mid] at b c
  refine ⟨?_,c.2⟩
  simp only [transact,←a.1,←b.1,c.1]

end DCH.IntervalTree.Sentinels.Symbolic.Support
