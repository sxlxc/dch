module
public import DCH.Unified.Merger.DisjointCoreBack.HullRun
public import DCH.Unified.Merger.DisjointCoreBack.PlacedRoute
import Mathlib.Tactic

/-! A walk of the new upper hull reads the outgoing bridge through the incident record. A missing outgoing bridge means that the next hull vertex is on the same lane. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreBack MergerBands
open TieBookWrapper (Heap Row Split Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace IndexedHull

open Hull (Edge Field PointAt Frame)
variable {x : Data} {j : Bypasses} {s : Mem} {h f g : Heap} {a b c : ℕ}
  {es : List Edge} {zs : List Job}

def Advance (x : Data) (h : Heap) (a b : ℕ) : Prop :=
  ∃ i, Field h a 6 (.ptr i) ∧
    ((Field h i 0 .nil ∧ Field h a 1 (.ptr b)) ∨
      ∃ (k : ℕ) (v : Loc), Field h i 0 (.ptr k) ∧ Field h k 1 (.ptr v.node) ∧ Hull.Contact x v ∧ v.addr = b)

inductive Path (x : Data) (h : Heap) : ℕ → ℕ → List Edge → Prop
  | stop {a : ℕ} (cur : PointAt x h a) : Path x h a a []
  | next {a b c : ℕ} {es : List Edge} (cur : PointAt x h a) (ne : a ≠ c) (step : Advance x h a b)
      (tail : Path x h b c es) : Path x h a c ((a,b)::es)

theorem advance_move (q : Advance x h a b) (fr : Hull.Frame x h g) : Advance x g a b := by
  have keep {i : ℕ} {k : Fin 10} {w : Word} (bound : k.val < 8) (f : Field h i k w) :
      Field g i k w := by
    obtain ⟨_,lk,eq⟩ := f
    obtain ⟨_,rd,same⟩ := fr.read _ _ lk
    exact ⟨_,rd,(same _ bound).trans eq⟩
  obtain ⟨i,l,m⟩ := q
  refine ⟨_,keep (by decide) l,?_⟩
  rcases m with ⟨nil,rd⟩|⟨k,v,ptr,lk,e,rfl⟩
  · exact .inl ⟨keep (by decide) nil,keep (by decide) rd⟩
  exact .inr ⟨k,v,keep (by decide) ptr,keep (by decide) lk,e,rfl⟩

theorem Path.first (q : Path x h a c es) : PointAt x h a := by
  cases q with
  | stop m | next m => exact m

theorem Path.move (q : Path x h a c es) (fr : Hull.Frame x h g) : Path x g a c es := by
  induction q with
  | stop m => exact .stop (m.move fr)
  | next m ne step _ ih => exact .next (m.move fr) ne (advance_move step fr) ih

def successor : TieBookWrapper.Code :=
  .seq 8 (rRead 0 6 4) (.seq 8 (rRead 4 0 4)
    (ifEq 4 8 (rRead 0 1 4) (.seq 8 (rRead 4 1 4) (TaggedBridgeSearch.resolveContactRoutine 4 4))))

def walk : TieBookWrapper.Code :=
  repeatWhileNeq 0 2 8 (.seq 8 successor ((Hull.hop 4).toRoutine 8))

theorem successor_runs (q : Advance x h a b) (t : Tracks x j h) (sp : Split s.heap h f)
    (cur : s.reg 0 = .ptr a) (nil : s.reg 8 = .nil) :
    ∃ u, successor.Runs s u 8 s.size ∧ u.heap = s.heap ∧ u.reg 4 = .ptr b ∧
      u.reg 0 = s.reg 0 ∧ u.reg 2 = s.reg 2 ∧ u.reg 8 = s.reg 8 := by
  obtain ⟨i,⟨_,lk,eq⟩,m⟩ := q
  have one := rRead_runs s 0 6 4 cur (sp.read lk)
  rw [eq] at one
  let v := s.put 4 (.ptr i)
  rcases m with ⟨⟨_,rd,zero⟩,⟨_,next_,ptr⟩⟩|⟨k,r,⟨_,rd,id⟩,⟨_,next_,ptr⟩,e,rfl⟩
  · have two := rRead_runs v 4 0 4 (show v.reg 4 = .ptr i from rfl) (sp.read rd)
    rw [zero] at two
    let y := v.put 4 .nil
    have test : y.reg 4 = y.reg 8 := nil.symm
    have three := rRead_runs y 0 1 4 cur (sp.read next_)
    rw [ptr] at three
    refine ⟨_,(Routine.seq_runs 8 one (Routine.seq_runs 8 two (ifEq_true test three))).mono
      (by decide) ?_,rfl,rfl,rfl,rfl,rfl⟩
    exact by change max s.size (max s.size (max s.size s.size)) ≤ s.size;simp
  have two := rRead_runs v 4 0 4 (show v.reg 4 = .ptr i from rfl) (sp.read rd)
  rw [id] at two
  let y := v.put 4 (.ptr k)
  have test : y.reg 4 ≠ y.reg 8 := by change Word.ptr k ≠ s.reg 8;rw [nil];simp
  have three := rRead_runs y 4 1 4 (show y.reg 4 = .ptr k from rfl) (sp.read next_)
  rw [ptr] at three
  obtain ⟨u,go,hp,hit,keep⟩ := Hull.lookup (s:=y.put 4 (.ptr r.node)) (r:=4) t e sp rfl
  refine ⟨_,(Routine.seq_runs 8 one (Routine.seq_runs 8 two
    (ifEq_false test (Routine.seq_runs 8 three go)))).mono le_rfl ?_,hp,hit,
    keep 0 (by decide),keep 2 (by decide),keep 8 (by decide)⟩
  change max s.size (max s.size (max s.size (max s.size s.size))) ≤ s.size
  simp

theorem walk_runs (q : Path x h a c es) (t : Tracks x j h) (sp : Split s.heap h f)
    (cur : s.reg 0 = .ptr a) (end_ : s.reg 2 = .ptr c) (nil : s.reg 8 = .nil) :
    ∃ u, walk.Runs s u (16*es.length+1) s.size ∧ Split u.heap (Hull.sew h es) f := by
  induction es generalizing a s h with
  | nil =>
    cases q
    exact ⟨_,whileNeq_done (cur.trans end_.symm),sp⟩
  | cons e es ih =>
    cases q with
    | @next a b _ _ p ne step tail =>
      obtain ⟨v,one,hp,dst,pos,stop,zero⟩ := successor_runs step t sp cur nil
      have part : Split v.heap h f := hp.symm ▸ sp
      obtain ⟨y,two,linked,top,keep⟩ := Hull.hop_runs part p tail.first (pos.trans cur) dst
      have fr := Hull.edge_frame p tail.first
      obtain ⟨u,go,out⟩ := ih (tail.move fr) (t.move fr.nodes) linked top
        ((keep 2 (by decide)).trans (stop.trans end_))
        ((keep 8 (by decide)).trans (zero.trans nil))
      have diff : s.reg 0 ≠ s.reg 2 := by simp [cur,end_,ne]
      have sv := one.output_size
      have sy := two.output_size
      exact ⟨_,(whileNeq_step diff (Routine.seq_runs 8 one two) go).mono
        (by simp only [List.length_cons];omega) (by omega),out⟩

end IndexedHull

end DCH.Unified.Merger.PhysMergerFinal.Finish
