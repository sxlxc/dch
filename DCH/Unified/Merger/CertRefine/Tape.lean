module

public import DCH.Unified.Merger.CertRefine.Side
public import DCH.Unified.Merger.CertRefine.Cuts
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.CertRefine.Seed.Tape
open PointerMachine HeapFrame DCH.Merger.Physical DCH.Unified.JoinDelete
open PerturbCmp SymbolicCreate
open FingerTree24Mut (Step)
open scoped Classical

abbrev Entry := ℕ × Cell
def row (a : ℕ) (next : Word) : Row :=
  Function.update (Function.update (Function.update (fun _ => .nil) 0 (.scalar 0)) 1 (.ptr a)) 2 next

def push : Step 16 10 := .seqList [.read 0 2 2,.read 0 1 0,.alloc 3,.const 0 4,.write 3 0 4,
  .write 3 1 2,.write 3 2 1,.copy 3 1]

def loop : Program := repeatWhileNeq 0 8 8 (push.toRoutine 8)
def routine : Program := .seq 8 Copy.init (.seq 8 loop (reverseSpine 2 1 0 2 8))
def reclaim : Program := freeSpine 2 0 1 8

structure Acc (s : Mem) (h f : Rows 10) (es : List Entry) (k : Cell → ℕ) : Prop where
  heap : s.heap = h ∪ f
  dis : h.Disjoint f
  keys : h.keys = (es.map Prod.fst).toFinset
  nd : (es.map Prod.fst).Nodup
  path : Spine 2 h (s.reg 1) (es.map Prod.fst)
  rows : ∀ e ∈ es, ∃ r, h.lookup e.1 = some r ∧ r 0 = .scalar 0 ∧ r 1 = .ptr (k e.2)

variable {s : Mem} {h f : Rows 10} {es : List Entry} {k : Cell → ℕ} {cs : List Cell}

theorem loop_runs (src : Release.Thread f k cs) (acc : Acc s h f es k)
    (cur : s.reg 0 = head cs) (nil : s.reg 8 = .nil) :
    ∃ t g ys, loop.Runs s t (17*cs.length+1) (s.size+cs.length) ∧ Acc t g f ys k ∧
      ys.map Prod.snd = cs.reverse ++ es.map Prod.snd := by
  induction cs generalizing s h es with
  | nil => exact ⟨s,h,es,whileNeq_done (cur.trans nil.symm),acc,rfl⟩
  | cons c cs ih =>
    obtain ⟨⟨r,l,n,p⟩,_,tail⟩ := src
    change s.reg 0 = .ptr c.addr at cur
    let a := s.heap.keys.sup Nat.succ
    let v := row (k c) (s.reg 1)
    let u : Mem := ⟨(((((s.put 2 (.ptr (k c))).put 0 (head cs)).put 3 (.ptr a)).put
      4 (.scalar 0)).put 1 (.ptr a)).reg,s.heap.insert a v⟩
    have rd : s.heap.lookup c.addr = some r := acc.heap ▸ under acc.dis l
    have ev : push.exec s = some u := by
      simp +decide [push,Step.seqList,Step.exec,cur,rd,n,p,u,Store.put,a,v,row]
    have go : (push.toRoutine 8).Runs s u 15 (s.size+1) := (Step.sound _ _ ev).1
    have fresh : a ∉ s.heap := fresh_notMem_heap _
    have away := fresh
    rw [acc.heap,Finmap.mem_union,not_or] at away
    have new : a ∉ es.map Prod.fst := by rw [← List.mem_toFinset,← acc.keys]; exact away.1
    have more : Acc u (h.insert a v) f ((a,c)::es) k := by
      refine ⟨?_,rows_disjoint_insert_left acc.dis away.2,?_,List.nodup_cons.mpr ⟨new,acc.nd⟩,
        ⟨by simp [u,Store.put],v,Finmap.lookup_insert _,?_⟩,?_⟩
      · change s.heap.insert a v = _
        rw [acc.heap,rows_insert_union away.2]
      · rw [keys_insert_eq,acc.keys,List.map_cons,List.toFinset_cons]
      · have eq : v 2 = s.reg 1 := by simp [v,row]
        rw [eq]
        exact acc.path.mono fun i m => Finmap.lookup_insert_of_ne _ (fun e => new (e ▸ m))
      intro x m
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨v,Finmap.lookup_insert _,by simp [v,row],by simp [v,row]⟩
      obtain ⟨z,lk,b,d⟩ := acc.rows x m
      exact ⟨z,(Finmap.lookup_insert_of_ne _ (fun (e : x.1 = a) => new (e ▸ (List.mem_map_of_mem m : x.1 ∈ es.map Prod.fst)))).trans lk,b,d⟩
    obtain ⟨t,g,ys,run,b,order⟩ := ih tail more (by simp +decide [u,Store.put])
      (by simp +decide [u,Store.put,nil])
    have size : u.size = s.size+1 := keys_insert_card_of_notMem v fresh
    have ne : s.reg 0 ≠ s.reg 8 := by simp [cur,nil]
    exact ⟨t,g,ys,(whileNeq_step (g:=8) ne go run).mono (by rw [List.length_cons];omega)
      (by rw [List.length_cons];omega),b,by simp [order]⟩

theorem front {w : Word} {ads : List ℕ} (p : Spine 2 h w ads) : w = Arena.front ads .nil := by
  cases ads with
  | nil => exact p
  | cons => exact p.1

private theorem cells {w : Word} {tag : Tag}
    (p : Spine 2 h w (es.map Prod.fst))
    (rows : ∀ e ∈ es, ∃ r, h.lookup e.1 = some r ∧ r 0 = .scalar 0 ∧ r 1 = .ptr (k e.2))
    (points : ∀ c ∈ es.map Prod.snd, TaggedPointRow h (k c) ⟨c.point,tag⟩) :
    PtCells h h ((es.map Prod.snd).map fun c => ⟨c.point,tag⟩) (es.map Prod.fst) := by
  induction es generalizing w with
  | nil => trivial
  | cons e es ih =>
    obtain ⟨_,v,l,rest⟩ := p
    obtain ⟨r,rd,b,a⟩ := rows e List.mem_cons_self
    obtain rfl := Option.some.inj (l.symm.trans rd)
    exact ⟨⟨_,_,l,b,a,front rest,points _ List.mem_cons_self⟩,
      ih rest (fun x m => rows x (.tail _ m)) (fun x m => points x (.tail _ m))⟩

theorem routine_runs {tag : Tag} (src : Release.Thread s.heap k cs)
    (points : ∀ c ∈ cs, TaggedPointRow s.heap (k c) ⟨c.point,tag⟩) (cur : s.reg 0 = head cs) :
    ∃ t g ads, routine.Runs s t (26*cs.length+11) (s.size+cs.length) ∧
      t.heap = g ∪ s.heap ∧ g.Disjoint s.heap ∧ g.keys = ads.toFinset ∧ ads.Nodup ∧
      ads.length = cs.length ∧ Spine 2 g (t.reg 0) ads ∧
      SymPtList t.heap (t.reg 0) (cs.map fun c => ⟨c.point,tag⟩) ads := by
  let u := (s.put 8 .nil).put 1 .nil
  have init : Copy.init.Runs s u 3 s.size :=
    (Routine.seq_runs 8 (rClear_runs s 8) (rClear_runs (s.put 8 .nil) 1)).mono le_rfl
      (max_le le_rfl le_rfl)
  have empty : Acc u ∅ s.heap [] k := by
    refine ⟨by simp [u,Store.put],fun _ m _ => Finmap.notMem_empty m,by simp,by simp,?_,by simp⟩
    change u.reg 1 = .nil; simp [u,Store.put]
  obtain ⟨v,h,es,go,a,order⟩ := loop_runs src empty (by simp [u,Store.put,cur]) (by simp [u,Store.put])
  simp only [List.map_nil,List.append_nil] at order
  have len : es.length = cs.length := by simpa using congrArg List.length order
  obtain ⟨t,g,rev,heap,dis,keys,path,fields,_⟩ := reverseSpine_runs 2 1 0 2 8
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    a.heap a.dis a.keys a.nd a.path
  have sz := go.output_size
  have ini : u.size = s.size := rfl
  have out : es.reverse.map Prod.snd = cs := by simp [order]
  refine ⟨t,g,(es.map Prod.fst).reverse,(Routine.seq_runs 8 init (Routine.seq_runs 8 go rev)).mono
    (by rw [List.length_map,len];omega) (by omega),heap,dis,by simp [keys,a.keys],
    by simpa using a.nd,by simp [len],path,front path,?_⟩
  rw [← out,← List.map_reverse]
  have on (i) (m : i ∈ es.reverse.map Prod.fst) : i ∈ g := by
    have hm : i ∈ g.keys := by simpa [keys,a.keys] using m
    exact hm
  apply cells (k:=k) (w:=t.reg 0)
  · rw [List.map_reverse]
    exact path.mono fun i mi => by
      rw [heap,Finmap.lookup_union_left (on i (by simpa using mi))]
  · intro x m
    obtain ⟨r,l,b,d⟩ := a.rows x (List.mem_reverse.mp m)
    obtain ⟨v,rd,same⟩ := fields _ _ l
    rw [heap,Finmap.lookup_union_left (on x.1 (List.mem_map_of_mem m))]
    exact ⟨v,rd,(same 0 (by decide)).trans b,(same 1 (by decide)).trans d⟩
  intro c m
  obtain ⟨r,l,rest⟩ := points c (out ▸ m)
  rw [heap]
  exact ⟨r,under dis l,rest⟩

theorem reclaim_runs {ads : List ℕ} (heap : s.heap = h ∪ f) (sep : h.Disjoint f)
    (keys : h.keys = ads.toFinset) (nd : ads.Nodup) (path : Spine 2 h (s.reg 0) ads) :
    ∃ t, reclaim.Runs s t (7*ads.length+3) s.size ∧ t.heap = f := by
  obtain ⟨t,run,eq,_⟩ := freeSpine_runs 2 0 1 8 (by decide) (by decide) (by decide)
    heap sep keys nd path
  exact ⟨t,run,eq⟩

def fromCore (side : Bool) : Program :=
  .seq 8 (rRead 9 (field side) 0) routine

theorem fromCore_runs {d : DCH.JoinDelete.Physical.Directory} {I : DCH.Merger.Inputs}
    {loc : DCH.Merger.LocatorTable} {root : ℕ} {owned : Rows 10}
    (rep : CoreRep d root I loc owned) (side : Bool)
    (dir : s.reg 9 = .ptr root) (inc : Contains owned s.heap) :
    ∃ t g ads, (fromCore side).Runs s t (26*(I.side side).length+13)
        (s.size+(I.side side).length) ∧
      t.heap = g ∪ s.heap ∧ g.Disjoint s.heap ∧ g.keys = ads.toFinset ∧ ads.Nodup ∧
      ads.length = (I.side side).length ∧ Spine 2 g (t.reg 0) ads ∧
      SymPtList t.heap (t.reg 0) ((I.side side).map fun p => ⟨p,label side⟩) ads := by
  obtain ⟨xs,key,r,lk,n,eq,thread,pts⟩ := source rep side
  let u := s.put 0 (head xs)
  have init : (rRead 9 (field side) 0).Runs s u 1 s.size := by
    rw [show u = s.put 0 (r (field side)) from by rw [n]]
    exact rRead_runs s 9 (field side) 0 dir (inc _ _ lk)
  have lift : Release.Thread s.heap key xs := by
    clear init u eq pts n
    induction xs with
    | nil => trivial
    | cons c cs ih =>
      obtain ⟨⟨v,rd,next,b⟩,m,tail⟩ := thread
      obtain ⟨w,l⟩ := Finmap.mem_iff.mp m
      exact ⟨⟨v,inc _ _ rd,next,b⟩,Finmap.mem_iff.mpr ⟨w,inc _ _ l⟩,ih tail⟩
  have good (c) (m : c ∈ xs) : TaggedPointRow s.heap (key c) ⟨c.point,label side⟩ := by
    obtain ⟨v,l,rest⟩ := pts c m
    exact ⟨v,inc _ _ l,rest⟩
  obtain ⟨t,g,ads,run,heap,dis,keys,nd,len,path,list⟩ :=
    routine_runs (s:=u) lift good (by simp [u,Store.put])
  have size : u.size = s.size := rfl
  rw [← eq,List.length_map,List.map_map]
  exact ⟨t,g,ads,(Routine.seq_runs 8 init run).mono (by omega) (by omega),
    heap,dis,keys,nd,len,path,list⟩

end DCH.Unified.Merger.CertRefine.Seed.Tape
