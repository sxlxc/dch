module

public import DCH.Unified.Merger.CertRefine.Open
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.CertRefine.Seed
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical PerturbCmp
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step Item C_pot_ins)
open Splitter (OpenTreeRep values extendCost)
open scoped Classical

def field (side : Bool) : Fin 10 := if side then 1 else 0
def label (side : Bool) : Tag := if side then .right else .left
def beginSide (side : Bool) : Splitter.Micro := .read 30 (field side) 31
def openSideRoutine (side : Bool) : Splitter.Code :=
  .seq 27 ((beginSide side).toRoutine 27) build

def Contains (h g : Rows 10) := ∀ i r, h.lookup i = some r → g.lookup i = some r

def Payloads (owned : Rows 10) (side : Bool) (ps : List Point) (ys : List Item) :=
  List.Forall₂ (fun (i : Item) (p : Point) => i.key = p.1 ∧
    ∃ a, i.payload = .ptr a ∧ SymbolicApply.TaggedPointRow owned a ⟨p,label side⟩) ys ps

variable {d : Directory} {I : Inputs} {loc : LocatorTable} {root : ℕ} {owned : Rows 10}

theorem source (rep : CoreRep d root I loc owned) (side : Bool) :
    ∃ cs k r, owned.lookup root = some r ∧ r (field side) = head cs ∧
      cs.map Cell.point = I.side side ∧ Release.Thread owned k cs ∧
      ∀ c ∈ cs, SymbolicApply.TaggedPointRow owned (k c) ⟨c.point,label side⟩ := by
  obtain ⟨A,B,out,a,b,load,chg,_,_,_,free,rfl,_⟩ := rep.graph
  obtain ⟨ta,tb,eq,_⟩ := Release.reachable load chg
  let row := directoryRow (head A) (head B) (head out)
  have inc (i) (m : i ∈ b.keys) : (b.insert root row).lookup i = b.lookup i :=
    Finmap.lookup_insert_of_ne _ (fun e => free (e ▸ Finmap.mem_keys.mp m))
  have point {tag ps xs h} (rep : ChainRep d tag ps xs h) (sub : Contains h a)
      (c) (m : c ∈ xs) :
      SymbolicApply.TaggedPointRow (b.insert root row) (Release.cache b c) ⟨c.point,tag⟩ := by
    obtain ⟨j,n,l,q⟩ := rep.rows c m
    obtain ⟨v,rd,fields,_⟩ := chg.2 _ _ (sub _ _ l)
    obtain ⟨w,lk,wf,_⟩ := chg.2 _ _ (sub _ _ q)
    have ptr : v 2 = .ptr j := by rw [fields 2 (by decide) (by decide)];simp [locatorRow]
    have addr : Release.cache b c = j := by simp [Release.cache,rd,ptr]
    rw [addr]
    refine ⟨w,(inc _ (Finmap.mem_of_lookup_eq_some lk)).trans lk,?_,?_,?_⟩
    · rw [wf 0 (by decide) (by decide)];simp [pointRow]
    · rw [wf 1 (by decide) (by decide)];simp [pointRow]
    rw [wf 2 (by decide) (by decide)];simp [pointRow]
  obtain ⟨l,r,rfl,dis,x,y⟩ := load.parts
  cases side
  · exact ⟨A,Release.cache b,row,Finmap.lookup_insert ..,by simp [row,directoryRow,field],
      x.points,ta.lift (fun i mi => inc i (eq ▸ List.mem_toFinset.mpr (List.mem_append_left _ mi))),
      point x (fun _ _ => under dis)⟩
  exact ⟨B,Release.cache b,row,Finmap.lookup_insert ..,by simp [row,directoryRow,field],
    y.points,tb.lift (fun i mi => inc i (eq ▸ List.mem_toFinset.mpr (List.mem_append_right _ mi))),
    point y (fun _ _ q =>
      (Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some q))).trans q)⟩

private theorem payloads {ys : List Item} {cs : List Cell} {k : Cell → ℕ} {side : Bool}
    (eq : values ys = entries k cs)
    (pts : ∀ c ∈ cs, SymbolicApply.TaggedPointRow owned (k c) ⟨c.point,label side⟩) :
    Payloads owned side (cs.map Cell.point) ys := by
  induction cs generalizing ys with
  | nil =>
    simp [values,entries] at eq
    subst ys; exact .nil
  | cons c cs ih =>
    cases ys with
    | nil => simp [values,entries] at eq
    | cons i ys =>
      simp only [values,entries,List.map_cons,List.cons.injEq,Prod.mk.injEq] at eq
      exact .cons ⟨eq.1.1,k c,eq.1.2,pts _ List.mem_cons_self⟩
        (ih eq.2 (fun x m => pts x (.tail _ m)))

theorem openSideRoutine_runs (rep : CoreRep d root I loc owned) (legal : I.Legal)
    (s : Splitter.Mem) (side : Bool) (inc : Contains owned s.heap) (dir : s.reg 30 = .ptr root) :
    ∃ t ys q g work, (openSideRoutine side).Runs s t work (s.size + 2*(I.side side).length + 1) ∧
      OpenTreeRep t ys q g s.heap ∧ Payloads owned side (I.side side) ys ∧
      t.reg 30 = .ptr root ∧ work + C_pot_ins*q ≤ (extendCost+8)*(I.side side).length + 15 := by
  obtain ⟨cs,k,r,l,e,eq,thread,pts⟩ := source rep side
  let u := s.put 31 (head cs)
  have read_ : ((beginSide side).toRoutine 27).Runs s u 1 s.size :=
    (Step.sound _ _ (by simp [beginSide,Step.exec,dir,inc _ _ l,e,u])).1
  have coords : Coordinates s.heap k cs := by
    intro c m
    obtain ⟨v,rd,x,_⟩ := pts c m
    exact ⟨v,inc _ _ rd,x⟩
  have sorted : (I.side side).Pairwise (fun x y => x.1 < y.1) := by
    cases side
    · change I.left.Pairwise _;rw [legal.1];exact upperChain_increasing _
    change I.right.Pairwise _;rw [legal.2];exact upperChain_increasing _
  have ord : (keys cs).Pairwise (· < ·) := by
    rw [← eq,List.pairwise_map] at sorted
    exact List.pairwise_map.mpr sorted
  have actual : Release.Thread u.heap k cs := by
    change Release.Thread s.heap k cs
    clear eq sorted ord coords pts e read_ u
    induction cs with
    | nil => trivial
    | cons c cs ih =>
      obtain ⟨⟨v,rd,n,p⟩,m,tail⟩ := thread
      obtain ⟨a,lk⟩ := Finmap.mem_iff.mp m
      exact ⟨⟨v,inc _ _ rd,n,p⟩,Finmap.mem_iff.mpr ⟨a,inc _ _ lk⟩,ih tail⟩
  obtain ⟨t,ys,q,g,w,run,a,out,save,cost⟩ := build_runs actual coords (by simp [u,Store.put]) ord
  have len : cs.length = (I.side side).length := by simpa using congrArg List.length eq
  rw [len] at cost
  have size : u.size = s.size := rfl
  exact ⟨t,ys,q,g,1+1+w,(Routine.seq_runs 27 read_ run).mono le_rfl (by omega),a,
    eq ▸ payloads out pts,save.trans (by simp +decide [u,Store.put,dir]),by omega⟩

end DCH.Unified.Merger.CertRefine.Seed
