module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ChordCreate
import Mathlib.Tactic

/-! Install a pinned shortcut at the front of the doubly linked list.
The physical input consists of the two end locators and the root. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Chord
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}


structure Window (h : Heap) (root : ℕ) (d : Bool) (l r : Loc) (vs : List Loc)
    (top : Option ℕ) : Prop where
  header : ∃ row, h.lookup root = some row ∧ row (cutHeadField d) = optPtr top
  post : Live h top
  left : ∃ row, h.lookup l.addr = some row ∧ row 2 = .ptr l.cache ∧ row 1 = next_ vs r
  right : ∃ row, h.lookup r.addr = some row ∧ row 2 = .ptr r.cache
  lp : TaggedPointRow h l.cache l.point
  rp : TaggedPointRow h r.cache r.point
  walk : Path h r vs
  inside : vs ≠ []

def opening (d : Bool) : Micro :=
  .seqList [.clear 8,.read 0 2 3,.read 1 2 7,.read 2 (cutHeadField d) 4,.read 0 1 0]

def install (d : Bool) : Code :=
  .seq 8 ((opening d).toRoutine 8) (.seq 8 create (.seq 8 mark
    (.seq 8 (poke 2 (cutHeadField d) 9) (poke 4 7 9))))

def placed (h : Heap) (root : ℕ) (d : Bool) (vs : List Loc) (top : Option ℕ) (i : ℕ) :=
  updField (updField (label h i vs) (some root) (cutHeadField d) (.ptr i)) top 7 (.ptr i)

structure Output (h g : Heap) (root : ℕ) (d : Bool) (l r : Loc)
    (vs : List Loc) (top : Option ℕ) (c : Cut) : Prop where
  split : ∃ a, Split g (placed h root d vs top c.addr) a ∧ Block a c l r top

@[simp] theorem placed_keys : (placed h root d vs top i).keys = h.keys := by
  simp [placed]

theorem Output.size (a : Output h g root d l r vs top c) : g.keys.card = h.keys.card + 3 := by
  obtain ⟨_,sp,blk⟩ := a.split
  rw [sp.size,placed_keys,blk.size]

theorem opening_runs (a : Window s.heap root d l r vs top)
    (lo : s.reg 0 = .ptr l.addr) (hi : s.reg 1 = .ptr r.addr) (tag : s.reg 2 = .ptr root) :
    ∃ t, ((opening d).toRoutine 8).Runs s t 9 s.size ∧ t.heap = s.heap ∧
      t.reg 0 = next_ vs r ∧ t.reg 1 = .ptr r.addr ∧ t.reg 2 = .ptr root ∧
      t.reg 3 = .ptr l.cache ∧ t.reg 7 = .ptr r.cache ∧ t.reg 4 = optPtr top ∧ t.reg 8 = .nil := by
  obtain ⟨_,rl,lc,next⟩ := a.left
  obtain ⟨_,rr,rc⟩ := a.right
  obtain ⟨_,rh,p⟩ := a.header
  let t := ((((s.put 8 .nil).put 3 (.ptr l.cache)).put 7 (.ptr r.cache)).put 4
    (optPtr top)).put 0 (next_ vs r)
  have ev : (opening d).exec s = some t := by
    simp +decide [opening,Step.exec,Step.seqList,Store.put,lo,hi,tag,rl,rr,rh,lc,rc,p,next,t]
  exact ⟨t,(Step.sound _ 8 ev).1,rfl,rfl,hi,tag,rfl,rfl,rfl,rfl⟩

theorem install_runs (a : Window s.heap root d l r vs top)
    (lo : s.reg 0 = .ptr l.addr) (hi : s.reg 1 = .ptr r.addr) (tag : s.reg 2 = .ptr root) :
    ∃ t c, (install d).Runs s t (5*vs.length+58) (s.size+3) ∧
      Output s.heap t.heap root d l r vs top c ∧ t.reg 9 = .ptr c.addr ∧
      t.reg 0 = .ptr r.addr ∧ t.reg 1 = .ptr r.addr ∧ t.reg 2 = .ptr root := by
  obtain ⟨u,begin_,hp,cur,last,hdr,x,y,head,nil⟩ := opening_runs a lo hi tag
  obtain ⟨v,g,c,alloc,part,blk,ptr,keep⟩ :=
    create_runs (l:=l) (r:=r) x y (hp.symm ▸ a.lp) (hp.symm ▸ a.rp) head
  rw [hp] at part
  have start : Split v.heap s.heap g := ⟨part.eq.trans (rows_union_comm part.sep),part.sep.symm⟩
  obtain ⟨w,run,out,end_,fixed⟩ := mark_runs a.walk start
    ((keep _ (by decide)).trans cur) ((keep _ (by decide)).trans last) ptr
  have cut : w.reg 9 = .ptr c.addr := (fixed _ (by decide)).trans ptr
  have topReg : w.reg 4 = optPtr top := (fixed _ (by decide)).trans ((keep _ (by decide)).trans head)
  have rootReg : w.reg 2 = .ptr root := (fixed _ (by decide)).trans ((keep _ (by decide)).trans hdr)
  have zero : w.reg 8 = .nil := (fixed _ (by decide)).trans ((keep _ (by decide)).trans nil)
  obtain ⟨_,rd,_⟩ := a.header
  have live : ∀ i, some root = some i → i ∈ label s.heap c.addr vs := by
    rintro _ ⟨⟩
    rw [←Finmap.mem_keys,label_keys,Finmap.mem_keys]
    exact Finmap.mem_of_lookup_eq_some rd
  have pub := poke_runs (s:=w) (o:=some root) (src:=2) (dst:=9) (cutHeadField d) rootReg zero cut
    (by intro i e;rw [out.eq,Finmap.keys_union];exact Finset.mem_union_left _ (Finmap.mem_keys.mpr (live _ e)))
  let z : Mem := ⟨w.reg,updField w.heap (some root) (cutHeadField d) (.ptr c.addr)⟩
  have next : Split z.heap _ g := out.poke live (cutHeadField d) (.ptr c.addr)
  have back := poke_runs (s:=z) (src:=4) (dst:=9) 7 topReg zero cut
    (by intro i e;rw [next.eq,Finmap.keys_union,updField_keys,label_keys]
        exact Finset.mem_union_left _ (a.post _ e))
  have final := next.poke (n:=top) (by
    intro i e;rw [←Finmap.mem_keys,updField_keys,label_keys];exact a.post _ e) 7 (.ptr c.addr)
  have go := Routine.seq_runs 8 begin_ (Routine.seq_runs 8 alloc (Routine.seq_runs 8 run
    (Routine.seq_runs 8 pub back)))
  refine ⟨_,c,go.mono (by omega) ?_,⟨_,final,blk⟩,cut,end_,
    (fixed _ (by decide)).trans ((keep _ (by decide)).trans last),rootReg⟩
  have sv := alloc.output_size
  have sw := run.output_size
  have sz : z.size ≤ w.size := pub.output_size
  change max s.size (max (u.size+3) (max v.size (max w.size z.size))) ≤ _
  have su : u.size = s.size := by rw [Store.size,hp];rfl
  omega

end DCH.Unified.Merger.PhysMergerFinal.Finish.Chord
