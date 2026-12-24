module

public import DCH.Parametric.TaggedMerger
public import DCH.Parametric.BlockReport
import Mathlib.Tactic

/-! Field-bearing newly exposed reports through recursive merger
replacements and tombstone flushing. Every parent consumes its actual
child's packet. Retained live entries keep their original input ticket. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Ticket
open Kinetic Merger JoinDelete
open scoped Classical

variable {P : Program}

def Reports (id : Point→ℕ) (r : CallResult (Store P)) :=
  ∃ xs,r.state.packet=some (named id xs) ∧ r.output.map (P.read r.state.core)=xs.map some

def certified (P : Program) (id : Point→ℕ) : Operations (Store P) :=
  {operations P id with
    create := fun a b out => (operations P id).create a b out ∧ Reports id out
    replace := fun s d i xs out => (operations P id).replace s d i xs out ∧ Reports id out}

theorem certReport {id r xs} (ok : Reports (P:=P) id r)
    (reads : r.output.map (P.read r.state.core)=xs.map some) : r.state.packet=some (named id xs) := by
  obtain ⟨ls,tagged,done⟩ := ok
  have eq : ls=xs := List.map_injective_iff.mpr (Option.some_injective _) (done.symm.trans reads)
  exact eq ▸ tagged

theorem certifiedSpec {rep φ C} (hs : BaseIdentity P rep φ C) (id : Point→ℕ) :
    Spec (certified P id) (Represents rep id) (fun s => φ s.core) (2*C+45) := by
  let old := spec hs id
  refine ⟨old.locators,old.live,?_,?_,?_,?_⟩
  · intro I hi
    obtain ⟨z,run⟩ := hs.coordinateSpec.create_total I hi
    obtain ⟨loc,rep,outs,pkt,_,_⟩ := new_fields hs id I hi z run
    let a := output (create (P:=P) (named id I.left) (named id I.right) z) (I.left.length+I.right.length)
    have call : (operations P id).create I.left I.right a := ⟨z,by simpa only [named_points] using run,by simp [a,named_len]⟩
    refine ⟨a,call,I.visible,pkt,?_⟩
    change a.output=_ at outs
    rw [outs,List.map_map]
    apply List.map_congr_left
    exact (old.locators a.state I loc rep).2
  · intro I hi r op;exact old.create_correct I hi r op.1
  · intro s I l hr d p xs hl
    obtain ⟨_,⟨bs,ok,_⟩,_⟩ := (show Represents rep id s I l from hr)
    obtain ⟨z,run⟩ := hs.coordinateSpec.replace_total s.core I l ⟨bs,ok⟩ d p xs hl
    obtain ⟨loc,rep,outs,pkt,_,_,_⟩ := change_fields hs id hr d p xs hl z run
    let a := output (replace (P:=P) s.core s.fields (named id xs) z) xs.length
    have call : (operations P id).replace s d (l.locate p) xs a := ⟨z,by simpa only [named_points] using run,by simp [a,named_len]⟩
    refine ⟨a,call,I.report (I.replace d p xs),pkt,?_⟩
    change a.output=_ at outs
    rw [outs,List.map_map]
    exact List.map_congr_left (fun p hp => (old.locators a.state _ loc rep).2 p (List.mem_filter.mp hp).1)
  · intro s I loc valid d p xs hl r op;exact old.replace_correct s I loc valid d p xs hl r op.1

abbrev Step (P : Program) := TraversalState (Store P)→Point→TraversalState (Store P)→List Named→Prop

inductive Raw (left right : Step P) : Step P
  | leaf (A B : List Point) (p : Point) (tm u : ℕ) :
      Raw left right ⟨.leaf (A++p::B),tm,u⟩ p ⟨.leaf (A++B),tm,u+1⟩ []
  | up {d c sibling m loc p tm u t xs}
      (child : (if d then right else left) ⟨c,tm,u⟩ p t xs)
      {ans : CallResult (Store P)} (call : replaceCall P m d (loc.locate p) xs ans)
      {report : List Named} (found : ans.state.packet=some report) (loc' : LocatorTable) :
      Raw left right ⟨forkAt d c sibling m loc,tm,u⟩ p
        ⟨forkAt d t.tree sibling ans.state loc',t.mergerTime+ans.time,t.mergerUnits+(1+xs.length+ans.output.length)⟩ report

inductive Flush (step : Step P) (live : Point→Bool) :
    TraversalState (Store P)→List Named→List Named→TraversalState (Store P)→List Named→ℕ→ℕ→ℕ→Prop
  | nil : Flush step live s [] acc s acc 0 0 0
  | keep (alive : live x.1=true) (tail : Flush step live s xs (x::acc) t out v d g) :
      Flush step live s (x::xs) acc t out (v+1) d g
  | drop (dead : live x.1=false) (del : step s x.1 t more)
      (inner : Flush step live t more acc u mid v d g) (tail : Flush step live u xs mid z out w e k) :
      Flush step live s (x::xs) acc z out (v+w+1) (d+e+1) (g+k+more.length)

def Tracks (id : Point→ℕ) (source : PhysicalStep (Store P)) (target : Step P) :=
  ∀ s p t xs,source s p t xs→target s p t (named id xs)

theorem rawTracks {id l r a b} (hl : Tracks (P:=P) id l a) (hr : Tracks id r b) :
    Tracks id (PathRun (certified P id) l r) (Raw a b) := by
  intro s p t xs h;cases h with
  | leaf => apply Raw.leaf
  | @up d c other core loc p tm u t ys child ans called report reads loc' =>
    have ck : (if d then b else a) ⟨c,tm,u⟩ p t (named id ys) := by
      cases d <;> first | exact hl _ _ _ _ child | exact hr _ _ _ _ child
    have namedOut := certReport called.2 reads
    simpa only [named_len] using Raw.up ck called.1 namedOut loc'

theorem flushTracks {id old phys live s xs acc t out v d g} (track : Tracks (P:=P) id old phys)
    (ran : CleanRun old live s xs acc t out v d g) :
    Flush phys live s (named id xs) (named id acc) t (named id out) v d g := by
  induction ran with
  | nil => exact .nil
  | keep alive _ ih => exact .keep alive ih
  | drop dead del _ _ inner tail => simpa only [named,List.map_cons,List.length_map] using Flush.drop dead (track _ _ _ _ del) inner tail

/-- The extractor recreation has no output packet; the caller retains the ordered live rows
from the flush while the original checked recreation installs the fresh root. -/
inductive Checked (live : Point→Bool) (f : Form) (ops : Operations (Store P))
    (checkedLeft : PhysicalStep (Store P)) (left right : Step P) : Step P
  | finish (raw : Raw left right s p t xs)
      (flush : Flush (Raw left right) live t xs [] u out.reverse v d g)
      (check : CheckRun ops f checkedLeft u z) : Checked live f ops checkedLeft left right s p z out

def TreeRun (ops : Operations (Store P)) (live : Point→Bool) : Form→Step P
  | .leaf => Checked live .leaf ops (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False)
  | .branch chk l r => Checked live (.branch chk l r) ops (CheckedRun.atForm ops live l) (TreeRun ops live l) (TreeRun ops live r)

theorem checkedTracks {id live} (f : Form) :
    Tracks id (CheckedRun.atForm (certified P id) live f) (TreeRun (certified P id) live f) := by
  have lift {f l r a b} (hl : Tracks (P:=P) id l a) (hr : Tracks id r b) :
      Tracks id (CheckedRun (certified P id) live f l r) (Checked live f (certified P id) l a b) := by
    intro s p t xs op
    cases op with
    | finish raw flush check =>
      have typed := flushTracks (rawTracks hl hr) flush
      rw [show named id xs.reverse=(named id xs).reverse from List.map_reverse ..] at typed
      exact .finish (rawTracks hl hr _ _ _ _ raw) typed check
  induction f with
  | leaf => exact lift (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h)
  | branch b l r il ir => exact lift il ir

inductive Erased (ops : Operations (Store P)) (f : Form) (live : Point→Bool) :
    TraversalState (Store P)→Point→TraversalState (Store P)→Bool→List Named→Prop
  | hidden (absent : p∉UpperChain s.store) : Erased ops f live s p s false []
  | visible (ran : TreeRun ops (markBit live p) f s p t xs) : Erased ops f live s p t true xs

theorem eraseTracks {id f live s p t hit xs} (ran : DeleteRun (certified P id) f live s p t hit xs) :
    Erased (certified P id) f live s p t hit (named id xs) := by
  cases ran with
  | hidden absent => exact .hidden absent
  | visible ran => exact .visible (checkedTracks _ _ _ _ _ ran)

end DCH.Parametric.Ticket
