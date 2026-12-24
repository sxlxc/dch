module

public import DCH.Hull.ChartBucketRisePatchManaged
import Mathlib.Tactic

/-! Ownership of the entire search stack on the six-field heap. The
temporary outer frames and their binary paths are outside the source
and outside the freshly allocated top marker. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open HierarchySeekMachine (Handles Stored descent)
open BucketMemory.Native.Historical (Preserves SideAt)
open Registry.Native (fresh)
open scoped Classical
open PairPage (identical)
open HierarchySeekMachine.Headers (Managed)

section
variable {addr slot : Handles} {fb : Row} {tag : Point→ℕ} {k : ℕ}
    {t : Sentinels.Symbolic.RecordKeys.Tree k} {arg : ℕ} {x : Key} {s u : Mem} {N : ℕ}

theorem lifted_fresh (s : Mem)
    (good : fb.Valid tag) (input : SideAt fb tag s.heap arg (.key x))
    {next} (tree : Stored addr slot fb tag (Arena.project s.heap) k t next)
    (atNode : s.reg (pin 20)=.ptr (addr k t)) (atSlot : s.reg (pin 19)=.ptr (slot k t))
    (query : s.reg (pin 22)=.ptr arg)
    (first : s.reg phead=.nil) (zero : s.reg null_=.nil)
    {after time peak} (exec_ : walk.Runs s after time peak) :
    Managed addr (Arena.project after.heap) s.heap.keys (after.reg (pin 28)) (descent x k t []).2 := by
  let a := NavigationArena.viewState s
  obtain ⟨v,h,run,ready,stack,chain,cut,valid,kept,size,save,degree⟩ :=
    HierarchySeekMachine.Headers.descent_runs addr slot fb tag a x k t good input.2 input.1 tree atNode atSlot query
  obtain ⟨u,ids,call,eq,managed,rows,head,null,meta_⟩ :=
    NavigationArena.track_runs HierarchySeekMachine.program allocates s first zero run
  have heap : Arena.project u.heap=v.heap := congrArg PointerMachine.Store.heap eq
  have reg (j) : u.reg (pin j)=v.reg (PageKeyMachine.port j) :=
    congrArg (fun z => z.reg (PageKeyMachine.port j)) eq
  have raw := HierarchySeekMachine.Headers.descent_fresh addr slot fb tag a x k t good input.2 input.1 tree atNode atSlot query run
  have keys : a.heap.keys=s.heap.keys := by simp [a,NavigationArena.viewState]
  rw [identical exec_ call,heap,reg,←keys]
  exact raw

end

variable {c : Config} {q : Rows 6} {epoch : Epoch} {k : ℕ} {fb : Row}
    {m : Fleet} {i N M : ℕ} {w : Word} {t : Sentinels.Symbolic.Tree (k+1)}

theorem resident_fresh (limit : PageKeyMachine.clock=N) (s : Mem)
    (old : Archive c s.heap m epoch q fb) (ready : Stream.Stable c s.heap m epoch fb w)
    (t : Sentinels.Symbolic.Tree (k+1)) (root : epoch.tree.root=.live (k+1) t)
    (x : Leaf) (input : SideAt fb c.tag q i (.key (Key.named c.tag x)))
    (query : s.reg (pin 22)=.ptr i) (atNode : s.reg (pin 20)=c.root)
    (side : s.reg (pin 21)=w)
    {after time peak} (exec_ : program.Runs s after time peak) :
    Managed (Locate.addr c) (Arena.project after.heap) (Insert.insert (fresh s.heap) s.heap.keys)
      (after.reg (pin 28)) (frames c x (k+1) t) := by
  obtain ⟨_,dir,_,_⟩ := old.index.routing.rows
  have nav := ready.index.hierarchy
  simp only [root,Root.named,Directory,Locate.Stored] at dir nav
  obtain ⟨slot,rep⟩ := nav
  obtain ⟨a,first,init_⟩ := start_runs s
  have promoted := rep.mono (NavigationSpliceRepack.projected init_.prev)
  have point := init_.point
  rw [side] at point
  have whole := top promoted point
  have addr : a.reg (pin 20)=.ptr (Locate.addr c (k+1) (tree c (k+1) t)) := by
    rw [init_.page,atNode,dir.1];rfl
  have arg : a.reg (pin 19)=.ptr (patch slot (k+1) (fresh s.heap) (k+1) (tree c (k+1) t)) := by
    simp [patch,init_.slot]
  obtain ⟨u,ids,second,path⟩ := lifted limit a old.fallback ((input.mono old.reads).mono init_.prev) whole
    addr arg (init_.arg.trans query) init_.first init_.zero
  have both := Routine.seq_runs null_ first second
  have raw := lifted_fresh a old.fallback ((input.mono old.reads).mono init_.prev) whole
    addr arg (init_.arg.trans query) init_.first init_.zero second
  have keys : a.heap.keys=Insert.insert (fresh s.heap) s.heap.keys := by
    rw [init_.heap];ext;simp [Finmap.mem_keys]
  rw [identical exec_ both,←keys]
  exact raw

theorem compare_fresh (limit : PageKeyMachine.clock=N)
    (s : Full) (old : Archive c s.heap m epoch q fb) (ready : Stream.Stable c s.heap m epoch fb w)
    (t : Sentinels.Symbolic.Tree (k+1)) (root : epoch.tree.root=.live (k+1) t)
    (x : Leaf) (input : SideAt fb c.tag q i (.key (Key.named c.tag x)))
    (query : s.reg (NavigationRoute.port 22)=.ptr i) (atNode : s.reg (NavigationRoute.port 20)=c.root)
    (side : s.reg (NavigationRoute.port 21)=w)
    {after time peak} (exec_ : compareLeaf.Runs s after time peak) :
    Managed (Locate.addr c) (Arena.project after.heap) (Insert.insert (fresh s.heap) s.heap.keys)
      (after.reg (NavigationRoute.port 28)) (frames c x (k+1) t) := by
  let a := RegisterMap.gather ports s
  obtain ⟨u,found,done,now_,stable⟩ := run limit a old ready t root x input query atNode side
  let b := RegisterMap.store ports s.reg u
  have first : (RegisterMap.program program ports).Runs s b (expense N c x (k+1) t)
      (s.size+1+count c x (k+1) t) := by
    have h := RegisterMap.runs program ports s.reg found
    unfold a at h;rw [RegisterMap.store_gather] at h;exact h
  have inside (j) : b.reg (ports j)=u.reg j := RegisterMap.inside ports s.reg u.reg j
  obtain ⟨_,_,_,_,path⟩ := done.path
  have arg : b.reg (NavigationRoute.port 22)=.ptr i := (inside (pin 22)).trans path.query
  obtain ⟨v,second,heap,sign,keep⟩ := BucketMemory.Native.Historical.compare_runs b 22 19 2
    old.fallback input.2 path.key.2 (input.mono now_.reads).1 path.key.1 arg
    ((inside (pin 19)).trans path.leaf)
  rw [show b.heap=u.heap from rfl] at heap
  have both := Routine.seq_runs (NavigationRoute.port 46) first second
  have raw := resident_fresh limit a old ready t root x input query atNode side found
  have path_ : v.reg (NavigationRoute.port 28)=u.reg (pin 28) :=
    (keep 28 (by decide)).trans (inside (pin 28))
  rw [identical exec_ both,heap,path_]
  exact raw

theorem Up.search_fresh (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (s : Full) (old : Archive c s.heap m epoch q fb) (ready : Stream.Stable c s.heap m epoch fb w)
    (root : epoch.tree.root=.live (k+1) t) (x : Leaf)
    (input : SideAt fb c.tag q i (.key (Key.named c.tag x)))
    (query : s.reg (NavigationRoute.port 22)=.ptr i) (atNode : s.reg (NavigationRoute.port 20)=c.root) (side : s.reg (NavigationRoute.port 21)=w)
    {after time peak} (exec_ : Up.search.Runs s after time peak) :
    Managed (Locate.addr c) (Arena.project after.heap) (Insert.insert (fresh s.heap) s.heap.keys)
      (after.reg (NavigationRoute.port 28)) (frames c x (k+1) t) := by
  obtain ⟨v,first,_,_,_⟩ := compareLeaf_runs limit compareTime s old ready t root x input query atNode side
  have raw := compare_fresh limit s old ready t root x input query atNode side first
  let u := v.put (NavigationRoute.port 46) (.scalar 0)
  have last : (testZero.routine 6).Runs v u 1 v.size := Assignment.runs rfl
  rw [identical exec_ (Routine.seq_runs (NavigationRoute.port 46) first last)]
  have ne : NavigationRoute.port 28 ≠ NavigationRoute.port 46 := by
    intro e
    have bad := congrArg Fin.val e
    change PageKeyMachine.Width+28=PageKeyMachine.Width+46 at bad
    omega
  simpa only [u,Store.put,Function.update_of_ne ne] using raw

/-- Data left by descending, enrolling the new leaf and popping the
bottom frame. The heap holding the original search stack can be framed
out across subsequent rewrites of resident navigation records. -/
structure Up.SearchStack (c : Config) (x : Leaf) (k : ℕ) (t : Sentinels.Symbolic.Tree (k+1))
    (before mid afterW : Full) (extra : Fin 16→Word) (dst : Split.Log.Mem) : Prop where
  raw : Managed (Locate.addr c) (Arena.project mid.heap) (Insert.insert (fresh before.heap) before.heap.keys)
    (mid.reg (NavigationRoute.port 28)) (frames c x (k+1) t)
  saved : afterW.reg (NavigationRoute.port 28)=mid.reg (NavigationRoute.port 28)
  call : Up.start.Runs (Up.take afterW extra) dst 27 afterW.size

end DCH.Primal.Physical.ChartIndex.Buckets.Seek
