module

public import DCH.Unified.Merger.SiteWorklist.Layout
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

open PerturbCmp SymbolicApply Color


def lineAt (h : Rows 10) (w : Word) : Option SymShortcut → Prop
  | none => w = .nil
  | some l => MergerReplace.Probe.Line h w l

def testLine (p : TaggedPoint) (l : Option SymShortcut) :=
  l.any (strictlyAbove p)

/-- An absent facing color needs no dummy supporting line. -/
def optionalBit (c d : Fin 32) : Routine Color.R 10 :=
  .seq (port 0) ((Step.clear (port d)).toRoutine (port 0))
    (ifEq (port c) (port d) (.skip _ _) (Color.bit c d))

def oracle := Routine.seq (port 0) (optionalBit 4 2) (optionalBit 5 3)
def cost := 2*(Color.clock+3)+1

theorem optionalBit_runs {s : Color.State} {a j : ℕ} {p : TaggedPoint}
    {c d : Fin 32} (cd : c ≠ d) (nd : 1 ≠ d) {l : Option SymShortcut}
    (item : s.reg (port 1) = .ptr a) (pay : Splitter.Points s.heap (.ptr a) (.ptr j))
    (pt : TaggedPointRow s.heap j p) (line : lineAt s.heap (s.reg (port c)) l) :
    ∃ t, (optionalBit c d).Runs s t (Color.clock+3) s.size ∧ t.heap = s.heap ∧
      t.reg (port d) = Splitter.bitWord (testLine p l) ∧
      ∀ i, i ≠ d → t.reg (port i) = s.reg (port i) := by
  let u := s.put (port d) .nil
  have clear : ((Step.clear (port d) : Step Color.R 10).toRoutine (port 0)).Runs s u 1 s.size :=
    (Step.sound _ _ rfl).1
  have keep (i) (h : i ≠ d) : u.reg (port i) = s.reg (port i) :=
    Function.update_of_ne (fun e => h (Fin.castAdd_inj.mp e)) ..
  have z : u.reg (port d) = .nil := by simp [u,Store.put]
  cases l with
  | none =>
    have e := (keep c cd).trans (show s.reg (port c) = .nil from line)
    exact ⟨u,(Routine.seq_runs (port 0) clear (ifEq_true (e.trans z.symm)
      (Routine.skip_runs u))).mono (by omega) (by have := clear.output_size;omega),rfl,z,keep⟩
  | some l =>
    obtain ⟨k,b,f,ptr,r⟩ := line
    have cur := (keep c cd).trans ptr
    obtain ⟨t,go,h,out,save⟩ := Color.bit_runs u c d (p:=p) (sc:=l)
      ((keep 1 nd).trans item) pay pt ⟨k,b,f,cur,r⟩
    have ne : u.reg (port c) ≠ u.reg (port d) := by simp [cur,z]
    exact ⟨t,(Routine.seq_runs (port 0) clear (ifEq_false ne go)).mono (by omega)
      (by have := clear.output_size;omega),h,out,fun i m => (save i m).trans (keep i m)⟩

structure Coloring (f : Rows 10) (l r : Word) (es : Entries)
    (c : ProtectedColoring es.length) (red blue : Option SymShortcut) : Prop where
  left : lineAt f l red
  right : lineAt f r blue
  samples : ∀ i : Fin es.length, ∃ a p, es[i].2 = .ptr a ∧ TaggedPointRow f a p ∧
    c.inspect (i.val+1) = (testLine p red, testLine p blue)

theorem lineAt.mono {f g : Rows 10} {w l} (h : lineAt f w l) (inc : Seed.Contains f g) :
    lineAt g w l := by
  cases l with
  | none => exact h
  | some l =>
    obtain ⟨j,b,c,e,v,u,d,lk,x,y,z,n,⟨m,rd,o⟩,⟨k,read,t⟩⟩ := h
    exact ⟨j,b,c,e,v,u,d,inc _ _ lk,x,y,z,n,⟨m,inc _ _ rd,o⟩,⟨k,inc _ _ read,t⟩⟩

theorem Coloring.correct {f l r es c red blue} (geo : Coloring f l r es c red blue) :
    Oracle oracle cost f l r es c := by
  intro i s a inc left right ptr pay
  obtain ⟨j,p,eq,⟨v,lk,data⟩,bits⟩ := geo.samples i
  rw [eq] at pay
  have pt : TaggedPointRow s.heap j p := ⟨v,inc _ _ lk,data⟩
  obtain ⟨u,go,h,b,k⟩ := optionalBit_runs (c:=4) (d:=2) (by decide) (by decide)
    ptr pay pt (left.symm ▸ geo.left.mono inc)
  have l' : lineAt u.heap (u.reg (port 5)) blue := by
    rw [h,k 5 (by decide),right];exact geo.right.mono inc
  obtain ⟨t,run,h',b',k'⟩ := optionalBit_runs (d:=3) (by decide) (by decide)
    ((k 1 (by decide)).trans ptr) (h.symm ▸ pay) (h.symm ▸ pt) l'
  have sz : u.size = s.size := congrArg (fun g : Rows 10 => g.keys.card) h
  rw [bits]
  exact ⟨t,(Routine.seq_runs (port 0) go run).mono (by unfold cost;omega) (by omega),
    h'.trans h,(k' 2 (by decide)).trans b,b',fun j x y => (k' j y).trans (k j x)⟩

end DCH.Unified.Merger.SiteWorklist
