module

public import DCH.Parametric.TicketTreeStitch
public import DCH.Machine.ArenaCoverage
import Mathlib.Tactic

/-! A complete intern call inside the shared release list. The caller
retains its frame and receives a pointer to the chosen ticket. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.TicketTree
open PointerMachine Columns.TreeMachine Merger.Physical.BridgeCode Kinetic
open Cslib.Algorithms.Lean RBTree
open scoped Classical


variable {h k : ArenaRows} {d : Directory} {b : TicketBook} {s t : Full}

theorem Local.transfer (rep : Local h s d b) (mem : At (Arena.project k) d b)
    (rt : t.reg 0=s.reg 0) (n : t.reg 16=s.reg 16) (e : t.reg 17=s.reg 17) :
    Local k t d b := by
  refine ⟨mem,?_,rt.trans rep.root_⟩
  unfold Numbers;rw [n,e];exact rep.count

theorem managed_spine {xs : List ℕ} (m : Arena.Managed (F:=4) h xs) : Spine h xs := by
  have sp := Arena.spine_of_thread (h:=Arena.project h) m.thread (fun i hi => by
    exact Finmap.mem_keys.mp ((Arena.project_keys _).symm ▸ m.live (List.mem_toFinset.mpr hi)))
  rw [Arena.heap_project] at sp
  exact sp

structure Pool (h : ArenaRows) (xs : List ℕ) (w : Word) (scope : Option (Finset ℕ) := none) : Prop where
  chain : Spine h xs
  nodup : xs.Nodup
  keys : Arena.covered scope xs.toFinset=h.keys
  head : w=Arena.front xs .nil

structure Extends (h k : ArenaRows) (d e : Directory) : Prop where
  live : h.keys⊆k.keys
  kept : ∀i∈h.keys,i∉d.area → k.lookup i=h.lookup i ∧ i∉e.area
  bound : k.keys.card≤h.keys.card+2
  tickets : ∀i∈d.ids,i∈e.ids ∧ e.coord i=d.coord i ∧ k.lookup i=h.lookup i

abbrev core (s : Wide) : Full := s.base (K:=1)
def augment : Routine 24 6 := .seq 0 (issue.bank 1) (stitch.code 0)

variable {frame : ArenaRows} {xs : List ℕ} {p : Point}
  {owners : LineMap.Table} {addr : Address → ℕ}

theorem augment_runs {scope : Option (Finset ℕ)} (s : Wide) (heap : s.heap=h ∪ frame) (dis : h.Disjoint frame)
    (rep : Local h (core s) d b) (start : s.reg 19=.nil) (old : Pool h xs (s.reg 23) scope)
    (x : s.reg 6=.scalar p.1) (y : s.reg 13=.scalar p.2)
    (one : Unique d b) (links : Matches d owners addr) :
    let c := (b.intern p).ret
    ∃ t k e zs,augment.Runs s t (49+18*cost d) (s.size+2) ∧ t.heap=k ∪ frame ∧
      k.Disjoint frame ∧ Extends h k d e ∧ Local k (core t) e c ∧ Pool k zs (t.reg 19) scope ∧
      Unique e c ∧ Matches e owners addr ∧ ∃ i∈e.ids,t.reg 18=.ptr i ∧ e.coord i=p := by
  obtain ⟨t,k,e,run,out⟩ := call (core s) heap dis rep x y start
  let w := t.extend (Store.extra (K:=1) s)
  have go := issue.bank_runs (Store.extra (K:=1) s) run
  unfold core at go
  rw [Store.extend_base] at go
  have size := out.bound
  have sub := out.expanded.live
  obtain ⟨ys,m,part,head⟩ := out.expanded.fresh
  have small : ys.length≤2 := by
    rw [←List.toFinset_card_of_nodup m.nodup,part,Finset.card_sdiff_of_subset sub];omega
  have apart : List.Disjoint ys xs := by
    intro i hi hx
    have inside := List.mem_toFinset.mpr hi
    rw [part] at inside
    exact (Finset.mem_sdiff.mp inside).2 (old.keys ▸ Arena.covered_subset scope _ (List.mem_toFinset.mpr hx))
  have prior := spine_meta old.chain sub out.expanded.meta_
  obtain ⟨u,g,end_,eq,join⟩ :=
    stitch_runs w out.union prior (managed_spine m) small apart m.nodup head old.head
  have full := Routine.seq_runs 0 go end_
  have keys : g.keys=k.keys := by rw [←Arena.project_keys (F:=4) g,join.data,Arena.project_keys]
  have live : k.Disjoint frame := out.apart
  have stored : At (Arena.project g) e (b.intern p).ret := join.data.symm ▸ out.local_.model
  obtain ⟨i,hit,word,read⟩ := out.located
  refine ⟨u,g,e,ys++xs,full.mono (by omega) (max_le le_rfl go.output_size),eq,?_,
    ⟨keys.symm ▸ sub,?_,keys.symm ▸ size,?_⟩,
    out.local_.transfer stored (join.held 0 (by decide)) (join.held 16 (by decide)) (join.held 17 (by decide)),
    ⟨join.spine,List.nodup_append.mpr ⟨m.nodup,old.nodup,fun _ hi _ hj eq => apart hi (eq.symm ▸ hj)⟩,?_,join.head⟩,
    out.unique rep one,links.extend out,i,hit,(join.held 18 (by decide)).trans word,?_⟩
  · intro i hi;exact live i (show i∈k.keys by rw [←keys];exact hi)
  · intro a ha miss
    have no : a∉ys := by
      intro mem
      have r := List.mem_toFinset.mpr mem
      rw [part] at r
      exact (Finset.mem_sdiff.mp r).2 ha
    rw [join.other a no];exact out.expanded.kept a ha miss
  · intro a ha
    have old_ : a∈h.keys := rep.model.areaKeys (Finset.mem_union_left _ ha)
    have no : a∉ys := by
      intro mem
      have fresh := List.mem_toFinset.mpr mem
      rw [part] at fresh
      exact (Finset.mem_sdiff.mp fresh).2 old_
    refine ⟨(out.survives a ha).1,out.coord ha,?_⟩
    rw [join.other a no,←Arena.heap_project (F:=4) k,RecordFields.lookup,
      out.expanded.meta_ _ old_,(out.survives a ha).2,←RecordFields.lookup,Arena.heap_project]
  · rw [List.toFinset_append,Arena.covered_union,keys,part,old.keys,Finset.sdiff_union_of_subset sub]
  · simp [Directory.coord,read]

end DCH.Parametric.Outer.Catalog.TicketTree
