module
public import DCH.Unified.Merger.DisjointCoreBack.Resolve
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row Mem Micro Split)
open FingerTree24Mut (Step)
open MergerBands
open scoped Classical

namespace Hull

inductive Through (x : Data) (h : Heap) : ℕ → List Job → ℕ → List Edge → Prop
  | nil {a} (p : PointAt x h a) : Through x h a [] a []
  | cons {a b} {z : Job} {zs es fs} (path : Path x h a z.l.addr es)
      (left : Contact x z.l) (right : Contact x z.r)
      (rest : Through x h z.r.addr zs b fs) :
      Through x h a (z::zs) b (es ++ (z.l.addr,z.r.addr)::fs)

variable {s : Mem} {x : Data} {j : Bypasses} {h g f : Heap}
  {a b : ℕ} {zs : List Job} {es : List Edge}

theorem Through.first (p : Through x h a zs b es) : PointAt x h a := by
  cases p with
  | nil m => exact m
  | cons path => exact path.first

theorem Through.move (p : Through x h a zs b es) (fr : Frame x h g) :
    Through x g a zs b es := by
  induction p with
  | nil m => exact .nil (m.move fr)
  | cons path l r _ ih => exact .cons (path.move fr) l r ih

def body : TieBookWrapper.Code := .seq 8 resolve (.seq 8 walk ((hop 6).toRoutine 8))
def crossLoop := repeatWhileNeq 1 8 8 body

theorem through_runs (p : Through x h a zs b es) (t : Tracks x j h)
    (sp : Split s.heap h g) (tape : Boxes f g zs)
    (cur : s.reg 0 = .ptr a) (top : s.reg 1 = boxHead zs) (nil : s.reg 8 = .nil) :
    ∃ u, crossLoop.Runs s u (22*zs.length+9*es.length+1) s.size ∧
      Split u.heap (sew h es) f ∧ u.reg 0 = .ptr b ∧ u.reg 2 = s.reg 2 ∧ Frame x h (sew h es) := by
  induction zs generalizing s h g a es with
  | nil =>
    cases p
    have eq : g = f := tape
    subst g
    exact ⟨_,whileNeq_done (top.trans nil.symm),sp,cur,rfl,.refl _ _⟩
  | cons z zs ih =>
    cases p with
    | @cons _ _ _ _ ls rs path l r rest =>
      obtain ⟨v,one,part,left,right,next_,k,stop,zero⟩ := resolve_runs t l r sp tape top
      obtain ⟨m,two,pair,pos,save⟩ := walk_runs path part (k.trans cur) left
      have fr := path.frame
      have west := path.last.move fr
      have east := rest.first.move fr
      obtain ⟨y,three,linked,last,keep⟩ := hop_runs pair west east pos
        ((save 6 (by decide) (by decide)).trans right)
      have change := fr.trans (edge_frame west east)
      obtain ⟨u,go,out,dst,end_,frame⟩ := ih (rest.move change) (t.move change.nodes) linked
        tape.2 last ((keep 1 (by decide)).trans ((save 1 (by decide) (by decide)).trans next_))
        ((keep 8 (by decide)).trans ((save 8 (by decide) (by decide)).trans (zero.trans nil)))
      have diff : s.reg 1 ≠ s.reg 8 := by
        rw [top,nil];simp [boxHead,front,optPtr]
      have sy := three.output_size
      have sm := two.output_size
      have sv := one.output_size
      have eq : sew h (ls ++ (z.l.addr,z.r.addr)::rs) =
          sew (stitch (sew h ls) (z.l.addr,z.r.addr)) rs := by simp [sew]
      rw [eq]
      exact ⟨_,(whileNeq_step diff (Routine.seq_runs 8 one (Routine.seq_runs 8 two three)) go).mono
        (by simp only [List.length_append,List.length_cons];omega) (by omega),out,dst,
        end_.trans ((keep 2 (by decide)).trans ((save 2 (by decide) (by decide)).trans stop)),
        change.trans frame⟩

def traverse : TieBookWrapper.Code :=
  .seq 8 crossLoop (.seq 8 (rCopy 2 5) walk)

def Route (x : Data) (h : Heap) (a : ℕ) (zs : List Job) (b : ℕ) (es : List Edge) :=
  ∃ c ls rs, Through x h a zs c ls ∧ Path x h c b rs ∧ es = ls ++ rs

theorem traverse_runs (p : Route x h a zs b es) (t : Tracks x j h)
    (sp : Split s.heap h g) (tape : Boxes f g zs) (cur : s.reg 0 = .ptr a)
    (top : s.reg 1 = boxHead zs) (end_ : s.reg 2 = .ptr b) (nil : s.reg 8 = .nil) :
    ∃ u, traverse.Runs s u (22*zs.length+9*es.length+5) s.size ∧
      Split u.heap (sew h es) f ∧ Frame x h (sew h es) := by
  obtain ⟨c,ls,rs,bridges,path,rfl⟩ := p
  obtain ⟨v,go,part,pos,keep,fr⟩ := through_runs bridges t sp tape cur top nil
  obtain ⟨u,run,out,_⟩ := walk_runs (s:=v.put 5 (v.reg 2)) (path.move fr) part pos (keep.trans end_)
  have sz := go.output_size
  rw [show sew h (ls++rs) = sew (sew h ls) rs from List.foldl_append]
  exact ⟨_,(Routine.seq_runs 8 go (Routine.seq_runs 8 (rCopy_runs _ 2 5) run)).mono
    (by rw [List.length_append];omega) (by change max _ (max v.size v.size) ≤ _;omega),
    out,fr.trans (path.move fr).frame⟩

end Hull

end DCH.Unified.Merger.DisjointCoreBack
