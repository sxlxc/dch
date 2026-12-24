module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseWalk
import Mathlib.Tactic

/-! Install the replacement chord by writing exactly two owner pointers.
If there is one hidden vertex, both stores target that same address. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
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

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

variable {n : ℕ} {gone : List Cut}

structure Prepared (h : Heap) (root : ℕ) (d : Bool) (l r v z : Loc) (top : Option ℕ) : Prop where
  header : ∃ row, h.lookup root = some row ∧ row (cutHeadField d) = optPtr top
  live : Live h top
  left : ∃ row, h.lookup l.addr = some row ∧ row 2 = .ptr l.cache ∧ row 1 = .ptr v.addr
  right : ∃ row, h.lookup r.addr = some row ∧ row 2 = .ptr r.cache ∧ row 3 = .ptr z.addr
  lp : TaggedPointRow h l.cache l.point
  rp : TaggedPointRow h r.cache r.point
  first : v.addr ∈ h
  last : z.addr ∈ h

def prepare (d : Bool) : Micro :=
  .seqList [.clear 8,.read 0 2 3,.read 1 2 7,.read 2 (cutHeadField d) 4,
    .read 0 1 5,.read 1 3 6]

def publish (d : Bool) : Code :=
  .seq 8 (poke 5 7 9) (.seq 8 (poke 6 7 9)
    (.seq 8 (poke 2 (cutHeadField d) 9) (poke 4 7 9)))

def install (d : Bool) : Code :=
  .seq 8 ((prepare d).toRoutine 8) (.seq 8 Chord.create (publish d))

def replace (d : Bool) : Code := .seq 8 (cross d) (install d)

theorem prepare_runs (a : Prepared s.heap root d l r v z top)
    (lo : s.reg 0 = .ptr l.addr) (hi : s.reg 1 = .ptr r.addr) (tag : s.reg 2 = .ptr root) :
    ∃ t, ((prepare d).toRoutine 8).Runs s t 11 s.size ∧ t.heap = s.heap ∧
      t.reg 0 = .ptr l.addr ∧ t.reg 1 = .ptr r.addr ∧ t.reg 2 = .ptr root ∧
      t.reg 3 = .ptr l.cache ∧ t.reg 7 = .ptr r.cache ∧ t.reg 4 = optPtr top ∧
      t.reg 5 = .ptr v.addr ∧ t.reg 6 = .ptr z.addr ∧ t.reg 8 = .nil := by
  obtain ⟨_,rl,lc,next_⟩ := a.left
  obtain ⟨_,rr,rc,prev_⟩ := a.right
  obtain ⟨_,rh,p⟩ := a.header
  let t := (((((s.put 8 .nil).put 3 (.ptr l.cache)).put 7 (.ptr r.cache)).put 4
    (optPtr top)).put 5 (.ptr v.addr)).put 6 (.ptr z.addr)
  have ev : (prepare d).exec s = some t := by
    simp +decide [prepare,Step.exec,Step.seqList,Store.put,lo,hi,tag,rl,rr,rh,lc,rc,p,next_,prev_,t]
  exact ⟨t,(Step.sound _ 8 ev).1,rfl,lo,hi,tag,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem write_runs {src : Fin 16} (k : Fin 10) (pos : s.reg src = optPtr p)
    (nil : s.reg 8 = .nil) (val : s.reg 9 = .ptr i) (sp : Split s.heap h f) (live : Live h p) :
    ∃ t, (poke src k 9).Runs s t 2 s.size ∧ t.reg = s.reg ∧
      Split t.heap (updField h p k (.ptr i)) f := by
  have go := poke_runs k pos nil val (fun j e => by
    rw [sp.eq,Finmap.keys_union];exact Finset.mem_union_left _ (live _ e))
  exact ⟨_,go,rfl,sp.poke (fun j e => Finmap.mem_keys.mp (live j e)) k (.ptr i)⟩

theorem publish_runs (a : Prepared h root d l r v z top) (sp : Split s.heap h f)
    (tag : s.reg 2 = .ptr root) (post : s.reg 4 = optPtr top)
    (one : s.reg 5 = .ptr v.addr) (two : s.reg 6 = .ptr z.addr)
    (nil : s.reg 8 = .nil) (cut : s.reg 9 = .ptr c.addr) :
    ∃ t, (publish d).Runs s t 11 s.size ∧ t.reg = s.reg ∧
      Split t.heap (Chord.placed h root d [v,z] top c.addr) f := by
  have live {i} (m : i ∈ h) : Live h (some i) := fun j eq =>
    Finmap.mem_keys.mpr ((Option.some.inj eq) ▸ m)
  obtain ⟨u,p₁,r₁,h₁⟩ := write_runs (p:=some v.addr) (src:=5) 7 one nil cut sp (live a.first)
  obtain ⟨w,p₂,r₂,h₂⟩ := write_runs (p:=some z.addr) (src:=6) 7 (by rw [r₁,two];rfl)
    (by rw [r₁,nil]) (i:=c.addr) (by rw [r₁,cut]) h₁ (by
      intro j eq;rw [updField_keys];exact live a.last j eq)
  obtain ⟨_,rh,_⟩ := a.header
  obtain ⟨y,p₃,r₃,h₃⟩ := write_runs (p:=some root) (src:=2) (cutHeadField d)
    (by rw [r₂,r₁,tag];rfl) (by rw [r₂,r₁,nil]) (i:=c.addr) (by rw [r₂,r₁,cut]) h₂
    (by intro j eq;rw [updField_keys,updField_keys];exact live (Finmap.mem_of_lookup_eq_some rh) j eq)
  obtain ⟨t,p₄,r₄,h₄⟩ := write_runs (p:=top) (src:=4) 7 (by rw [r₃,r₂,r₁,post])
    (by rw [r₃,r₂,r₁,nil]) (i:=c.addr) (by rw [r₃,r₂,r₁,cut]) h₃
    (by intro j eq;rw [updField_keys,updField_keys,updField_keys];exact a.live j eq)
  have u₁ := p₁.output_size
  have u₂ := p₂.output_size
  have u₃ := p₃.output_size
  exact ⟨_,(Routine.seq_runs 8 p₁ (Routine.seq_runs 8 p₂ (Routine.seq_runs 8 p₃ p₄))).mono
    (by omega) (by omega),by rw [r₄,r₃,r₂,r₁],h₄⟩

theorem install_runs (a : Prepared s.heap root d l r v z top)
    (lo : s.reg 0 = .ptr l.addr) (hi : s.reg 1 = .ptr r.addr) (tag : s.reg 2 = .ptr root) :
    ∃ t c, (install d).Runs s t 64 (s.size+3) ∧
      Chord.Output s.heap t.heap root d l r [v,z] top c ∧ t.reg 9 = .ptr c.addr ∧
      t.reg 0 = .ptr l.addr ∧ t.reg 1 = .ptr r.addr ∧ t.reg 2 = .ptr root := by
  obtain ⟨u,begin_,hp,cur,last,hdr,x,y,head,one,two,nil⟩ := prepare_runs a lo hi tag
  obtain ⟨w,g,c,alloc,part,blk,ptr,keep⟩ :=
    Chord.create_runs (l:=l) (r:=r) x y (hp.symm ▸ a.lp) (hp.symm ▸ a.rp) head
  rw [hp] at part
  have sp : Split w.heap s.heap g := ⟨part.eq.trans (rows_union_comm part.sep),part.sep.symm⟩
  obtain ⟨t,pub,eq,done⟩ := publish_runs (c:=c) a sp ((keep _ (by decide)).trans hdr)
    ((keep _ (by decide)).trans head) ((keep _ (by decide)).trans one)
    ((keep _ (by decide)).trans two) ((keep _ (by decide)).trans nil) ptr
  have sz := alloc.output_size
  have su : u.size = s.size := by rw [Store.size,hp];rfl
  refine ⟨_,_,(Routine.seq_runs 8 begin_ (Routine.seq_runs 8 alloc pub)).mono
    (by omega) (by omega),⟨_,done,blk⟩,?_,?_,?_,?_⟩ <;> rw [eq]
  · exact ptr
  · exact (keep _ (by decide)).trans cur
  · exact (keep _ (by decide)).trans last
  exact (keep _ (by decide)).trans hdr

theorem replace_runs (path : Walk root d r s.heap l g n gone)
    (a : Prepared g root d l r v z top)
    (lo : s.reg 0 = .ptr l.addr) (hi : s.reg 1 = .ptr r.addr) (tag : s.reg 2 = .ptr root) :
    ∃ t c, (replace d).Runs s t (39*n+74) (s.size+3) ∧
      Chord.Output g t.heap root d l r [v,z] top c ∧ t.reg 9 = .ptr c.addr ∧
      t.reg 0 = .ptr l.addr ∧ t.reg 1 = .ptr r.addr ∧ t.reg 2 = .ptr root := by
  obtain ⟨u,walk,eq,x,y,hdr⟩ := cross_runs path lo hi tag
  subst g
  obtain ⟨t,c,install,out,cut,left,right,hdr⟩ := install_runs a x y hdr
  have size := walk.output_size
  exact ⟨_,_,(Routine.seq_runs 8 walk install).mono (by omega) (by omega),
    out,cut,left,right,hdr⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
