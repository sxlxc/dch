module

public import DCH.Hull.ChartBucketLocation
import Mathlib.Tactic

/-! The publication packet contains one shared destination record and
one row per line. Every allocation joins a private list for reclamation.
The old rows in the index and in the endpoint archive remain unchanged. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Payload
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys (Row)
open BucketMemory.Native.Historical (Preserves)
open Batch (Cell Cells Edits ValidArgs)
open Arena (front)
open scoped Classical

def group (owner lo hi : Word) : Cell := ![owner,lo,hi,.nil,.nil,.nil]
def record (source : Cell) (g : ℕ) (tail prev : Word) : Cell :=
  ![tail,source 1,source 2,source 3,.ptr g,prev]

/-- A stack of source arcs. The publisher pushes them in report order,
so consuming the stack by prepending restores the original order. -/
def Source (c : Config) (q : Rows 6) (fb : Row) (args : Cell) : Word → Edits → Prop
  | cursor,[] => cursor=.nil
  | cursor,(i,d)::xs =>
    ∃a row,cursor=.ptr a ∧ q.lookup a=some row ∧ c.line i ∧
      row 1=.ptr (c.registry.nodes.address (.line i)) ∧ ValidArgs c q fb row args d ∧
      Source c q fb args (row 0) xs

structure Added (base h : Rows 6) (ids : List ℕ) : Prop where
  fresh : Disjoint base.keys ids.toFinset
  frame : ∀i∈base.keys,h.lookup i=base.lookup i
  keys : h.keys=base.keys∪ids.toFinset

theorem Added.base {base h ids} (ok : Added base h ids) : Preserves base h :=
  fun i _row rd => (ok.frame i (Finmap.mem_of_lookup_eq_some rd)).trans rd

theorem Added.live {base h ids} (ok : Added base h ids) : ids.toFinset ⊆ h.keys := by
  rw [ok.keys];exact Finset.subset_union_right

theorem Added.cons {base h ids} (ok : Added base h ids) {a : ℕ} (new_ : a∉h.keys) (row : Cell) :
    Added base (h.insert a row) (a::ids) := by
  have outside : a∉base.keys := fun hit => new_ (ok.keys ▸ Finset.mem_union_left _ hit)
  refine ⟨by simpa [Finset.disjoint_insert_right] using And.intro outside ok.fresh,?_,?_⟩
  · intro j live
    exact (Finmap.lookup_insert_of_ne _ (show j ≠ a from fun eq => outside (eq ▸ live))).trans (ok.frame _ live)
  · have eq : (h.insert a row).keys=insert a h.keys := by ext i;simp [Finmap.mem_keys]
    rw [eq,ok.keys]
    ext i;simp

theorem kept {h k : Rows 6} (keep : Preserves h k) : h.keys ⊆ k.keys := by
  intro i hit
  obtain ⟨v,rd⟩ := Finmap.mem_iff.mp hit
  exact Finmap.mem_of_lookup_eq_some (keep i v rd)

private theorem inserted {h : Rows 6} {i : ℕ} (new_ : i∉h.keys) (row : Cell) :
    Preserves h (h.insert i row) := by
  intro j z rd
  have ne : j≠i := fun eq => new_ (eq ▸ Finmap.mem_of_lookup_eq_some rd)
  exact (Finmap.lookup_insert_of_ne _ ne).trans rd

theorem pair_mono {q q' fb tag x y l r} (a : PairAt q fb tag x y l r)
    (keep : Preserves q q') : PairAt q' fb tag x y l r := by
  obtain ⟨p,b,px,by_,lo,hi⟩ := a
  exact ⟨p,b,px,by_,lo.mono keep,hi.mono keep⟩

theorem args_mono {c q q' fb row row' arg d} (ok : ValidArgs c q fb row arg d)
    (keep : Preserves q q') (lo : row' 2=row 2) (hi : row' 3=row 3) :
    ValidArgs c q' fb row' arg d := by
  cases d with
  | none => exact ok
  | some v =>
    obtain ⟨active,ptr,key,chunk⟩ := ok
    exact ⟨active,ptr,by rw [lo,hi];exact pair_mono key keep,pair_mono chunk keep⟩

theorem cells_mono {c q q' fb head xs} (old : Cells c q fb head xs)
    (keep : Preserves q q') : Cells c q' fb head xs := by
  induction xs generalizing head with
  | nil => exact old
  | cons x xs ih =>
    obtain ⟨i,d⟩ := x
    obtain ⟨a,b,r,g,ptr,rd,to_,group_,line,label,ok,tail⟩ := old
    exact ⟨a,b,r,g,ptr,keep _ _ rd,to_,keep _ _ group_,line,label,args_mono ok keep rfl rfl,ih tail⟩

theorem spine_mono {h k : Rows 6} {ids : List ℕ} (old : Arena.SpineAt (F:=4) 5 h ids)
    (keep : ∀j∈ids,k.lookup j=h.lookup j) : Arena.SpineAt (F:=4) 5 k ids := by
  induction ids with
  | nil => trivial
  | cons i ids ih =>
    obtain ⟨⟨row,rd,link⟩,rest⟩ := old
    exact ⟨⟨row,(keep _ List.mem_cons_self).trans rd,link⟩,ih rest (fun j hj => keep _ (.tail _ hj))⟩

structure Temp (base q h view : Rows 6) (ids : List ℕ) : Prop where
  physical : Added base h ids
  archive : Added q view ids
  reads : Preserves view h
  spine : Arena.SpineAt (F:=4) 5 h ids
  unique : ids.Nodup

theorem Temp.nil {q base} (reads : Preserves q base) : Temp base q base q [] :=
  ⟨⟨by simp,fun _ _ => rfl,by simp⟩,⟨by simp,fun _ _ => rfl,by simp⟩,reads,trivial,by simp⟩

theorem Temp.cons {base q h view ids} (ok : Temp base q h view ids) {a : ℕ} (new_ : a∉h.keys)
    (r : Cell) (link : r 5=front ids .nil) :
    Temp base q (h.insert a r) (view.insert a r) (a::ids) := by
  have fresh : a∉view.keys := fun hit => new_ (kept ok.reads hit)
  have free : a∉ids := fun hit => new_ (ok.physical.live (List.mem_toFinset.mpr hit))
  refine ⟨ok.physical.cons new_ r,ok.archive.cons fresh r,?_,
    ⟨⟨r,Finmap.lookup_insert _,link⟩,spine_mono ok.spine ?_⟩,List.nodup_cons.mpr ⟨free,ok.unique⟩⟩
  · intro j row rd
    by_cases eq : j=a
    · subst j;simpa using rd
    · rw [Finmap.lookup_insert_of_ne _ eq] at rd ⊢
      exact ok.reads j row rd
  · intro j hj
    exact Finmap.lookup_insert_of_ne _ (fun eq => free (eq ▸ hj))

structure Built (c : Config) (fb : Row) (base q h view : Rows 6) (args : Cell) (g : ℕ)
    (ids : List ℕ) (xs : Edits) : Prop where
  temp : Temp base q h view (ids++[g])
  group_ : view.lookup g=some args
  edits : Cells c view fb (front ids .nil) xs
  links : ∀src, Support.Group c fb (args 1) (args 2) xs src →
    Support.Links c view src fb (front ids .nil) xs
  size : ids.length=xs.length
  plain : ∀j∈ids,∀row,view.lookup j=some row → ∀v,row 0≠.scalar v

theorem Built.start {c fb base q g} (reads : Preserves q base) (free : g∉base.keys) (x y z : Word) :
    Built c fb base q (base.insert g (group x y z)) (q.insert g (group x y z)) (group x y z) g [] [] :=
  ⟨(Temp.nil reads).cons free _ rfl,Finmap.lookup_insert _,rfl,fun _ _ => trivial,rfl,by simp⟩

theorem Built.cons {c fb base q h view args g ids xs} (old : Built c fb base q h view args g ids xs)
    {i d row} (line : c.line i) (ptr : row 1=.ptr (c.registry.nodes.address (.line i)))
    (ok : ValidArgs c q fb row args d) {a : ℕ} (free : a∉h.keys) :
    let cell := record row g (front ids .nil) (front (ids++[g]) .nil)
    Built c fb base q (h.insert a cell) (view.insert a cell) args g (a::ids) ((i,d)::xs) := by
  let cell := record row g (front ids .nil) (front (ids++[g]) .nil)
  have fresh : a∉view.keys := fun hit => free (kept old.temp.reads hit)
  have keep := inserted fresh cell
  have next := old.temp.cons free cell rfl
  refine ⟨next,keep _ _ old.group_,⟨a,g,cell,args,rfl,Finmap.lookup_insert _,rfl,
    keep _ _ old.group_,line,ptr,args_mono ok next.archive.base rfl rfl,cells_mono old.edits keep⟩,
    ?_,congrArg Nat.succ old.size,?_⟩
  · intro src group_
    exact ⟨a,g,cell,args,rfl,Finmap.lookup_insert _,rfl,keep _ _ old.group_,
      group_ _ List.mem_cons_self,(old.links src (fun x hx => group_ _ (.tail _ hx))).more keep⟩
  intro j hj r rd v
  by_cases eq : j=a
  · subst j;rw [Finmap.lookup_insert] at rd
    obtain rfl := Option.some.inj rd
    change front ids .nil≠.scalar v
    cases ids <;> simp [front]
  · rw [Finmap.lookup_insert_of_ne _ eq] at rd
    exact old.plain j ((List.mem_cons.mp hj).resolve_left eq) _ rd v

end DCH.Primal.Physical.ChartIndex.Buckets.Payload
