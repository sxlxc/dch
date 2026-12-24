module

public import DCH.Hull.ChartEpochMaintain
import Mathlib.Tactic

/-! An epoch ticket is the owner handle in field four of the newly
allocated live row. Its field two points back to the current live
row. Reusing a ticket therefore supersedes the previous tombstone. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Roster
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog
open Merger.Physical.BridgeCode (Script Atom)
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D}
  {j K : ℕ} {a b : Tagged hs hp j} {h frame : Rows 6} {v : Image a}
  {H : Header K} {ticket i : ℕ} {r : Row}

def bindTicket (h : Rows 6) (a : ℕ) (r : Row) (i : ℕ) :=
  h.insert a (Function.update r 2 (.ptr i))

def bindCode (K : ℕ) : Script (9+K) 6 := .seq
  (.atom (.read (port 6) 4 (port 4))) (.atom (.write (port 4) 2 (port 6)))

def bind (K : ℕ) := (bindCode K).code (port 0)

theorem bind_changed (rd : h.lookup ticket=some r) (i : ℕ) :
    Changed h (bindTicket h ticket r i) [ticket] := by
  refine ⟨?_,fun a miss => Finmap.lookup_insert_of_ne _ (by simpa using miss),?_⟩
  · ext a
    simp only [bindTicket,Finmap.mem_keys,Finmap.mem_insert]
    exact ⟨fun x => x.elim (fun eq => eq.symm ▸ Finmap.mem_of_lookup_eq_some rd) id,Or.inr⟩
  · intro a row_ old
    by_cases eq : a=ticket
    · subst a;cases Option.some.inj (old.symm.trans rd)
      exact ⟨_,Finmap.lookup_insert _,rfl,rfl,rfl,rfl⟩
    · exact ⟨row_,(Finmap.lookup_insert_of_ne _ eq).trans old,rfl,rfl,rfl,rfl⟩

theorem bind_runs (s : Memory K 6) (union : s.heap=h ∪ frame) (dis : h.Disjoint frame)
    (loc : s.reg (port 6)=.ptr i) (owner : ∃w,h.lookup i=some w ∧ w 4=.ptr ticket)
    (rd : h.lookup ticket=some r) :
    ∃ t,(bind K).Runs s t 3 s.size ∧ t.heap=bindTicket h ticket r i ∪ frame ∧
      (bindTicket h ticket r i).Disjoint frame ∧ t.extra=s.extra ∧
      t.reg (port 4)=.ptr ticket ∧ t.reg (port 6)=.ptr i ∧
      ∀j : Fin 9,j≠4 → t.reg (port j)=s.reg (port j) := by
  obtain ⟨w,lookup,link⟩ := owner
  have line := Finmap.mem_of_lookup_eq_some lookup
  have live := Finmap.mem_of_lookup_eq_some rd
  let t : Memory K 6 := ⟨(s.put (port 4) (.ptr ticket)).reg,bindTicket h ticket r i ∪ frame⟩
  have ev : (bindCode K).exec s=some t := by
    simp [bindCode,Script.exec,Atom.exec,Store.put,port_diff,loc,union,
      Finmap.lookup_union_left line,Finmap.lookup_union_left live,lookup,link,rd,
      Finmap.insert_union,t,bindTicket]
  refine ⟨t,((bindCode K).sound (port 0) ev).1,rfl,(bind_changed rd i).disjoint dis,
    ?_,rfl,?_,?_⟩
  · funext a;exact Function.update_of_ne (slot_ne a 4) ..
  · simpa [t,Store.put,port_diff] using loc
  · intro j ne;exact Function.update_of_ne (port_diff ne) ..

variable {scope : Option (Finset ℕ)}

theorem Mounted.bound {m : Fin K → Word} (ok : Mounted H ⟨m,h⟩ v scope)
    (miss : ticket∉v.live) (rd : h.lookup ticket=some r) (i : ℕ) :
    Mounted H ⟨m,bindTicket h ticket r i⟩ v scope := by
  have patch := bind_changed rd i
  refine ⟨ok.level,ok.count,⟨?_,ok.roster.chain,ok.roster.nodup⟩,patch.spine ok.release,
    ok.unique,ok.cover.trans patch.keys.symm,ok.first,ok.chain⟩
  intro a ha
  obtain ⟨w,lookup,fields⟩ := ok.roster.rows _ ha
  have ne : a≠ticket := fun eq => miss (eq ▸ ha)
  exact ⟨w,(Finmap.lookup_insert_of_ne _ ne).trans lookup,fields⟩

def boundInsert (H : Header K) : Routine (9+K) 6 :=
  .seq (port 0) (edit H false push) (bind K)

structure Bound (H : Header K) (v : Image a) (p : Point) (s : Memory K 6)
    (h : Rows 6) (ticket : ℕ) (r : Row) (z : Image b) (u : Memory K 6) (k : Rows 6) (scope : Option (Finset ℕ) := none) : Prop where
  added : ∃ t own,Added H v p s h z t own scope ∧ u.extra=t.extra ∧
    k=bindTicket own ticket r (s.heap.keys.sup Nat.succ) ∧
    Changed own k [ticket]
  mounted : Mounted H ⟨u.extra,k⟩ z scope
  kept : Held H s u
  order : z.live=s.heap.keys.sup Nat.succ::v.live
  all_ : z.all_=s.heap.keys.sup Nat.succ::v.all_
  values : z.values=Function.update v.values (s.heap.keys.sup Nat.succ) p
  address : u.reg (port 6)=.ptr (s.heap.keys.sup Nat.succ)
  handle : u.reg (port 4)=.ptr ticket
  pointsTo : k.lookup ticket=some (Function.update r 2 (.ptr (s.heap.keys.sup Nat.succ)))
  owner : ∃w,k.lookup (s.heap.keys.sup Nat.succ)=some w ∧ w 4=.ptr ticket
  untouched : ∀i,i≠ticket → i∉z.live → k.lookup i=h.lookup i

theorem bound_insert_runs (d : Distinct H) (s : Memory K 6) (p : Point) (big room fresh)
    (union : s.heap=h ∪ frame) (dis : h.Disjoint frame) (ok : Mounted H ⟨s.extra,h⟩ v scope)
    (arg : Argument s p) (handle : s.reg (port 4)=.ptr ticket)
    (rd : h.lookup ticket=some r) (miss : ticket∉v.live) :
    ∃(t : Memory K 6) (k : Rows 6) (z : Image (a.add p big room fresh).ret),
      (boundInsert H).Runs s t 48 (s.size+1) ∧ t.heap=k ∪ frame ∧ k.Disjoint frame ∧
      Bound H v p s h ticket r z t k scope := by
  obtain ⟨t,k,z,go,heap,apart,added⟩ :=
    insert_runs d s p big room fresh union dis ok arg
  let idx := s.heap.keys.sup Nat.succ
  have present : ticket∈s.heap.keys := by
    rw [union,Finmap.keys_union]
    exact Finset.mem_union_left _ (Finmap.mem_of_lookup_eq_some rd)
  have ne : ticket≠idx := Nat.ne_of_lt (Finset.le_sup (f:=Nat.succ) present)
  have outside : ticket∉z.live := by
    rw [added.order]
    exact mt List.mem_cons.mp (not_or.mpr ⟨ne,miss⟩)
  have same : k.lookup ticket=some r := (added.untouched _ outside).trans rd
  obtain ⟨w,lookup,link⟩ := added.owner
  obtain ⟨u,put,last,kept,regs,owner,addr,_⟩ := bind_runs t heap apart added.address
    ⟨w,lookup,link.trans handle⟩ same
  have full := Routine.seq_runs (port 0) go put
  refine ⟨u,_,z,full.mono le_rfl (max_le le_rfl go.output_size),last,kept,
    ⟨⟨t,k,added,regs,rfl,bind_changed same _⟩,?_,?_,added.order,added.all_,added.values,
      addr,owner,Finmap.lookup_insert _,?_,?_⟩⟩
  · rw [regs];exact added.mounted.bound outside same _
  · intro j hl hp ha;rw [regs];exact added.kept j hl hp ha
  · exact ⟨w,(Finmap.lookup_insert_of_ne _ (Ne.symm ne)).trans lookup,link.trans handle⟩
  · intro i hi out
    exact (Finmap.lookup_insert_of_ne _ hi).trans (added.untouched _ out)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Roster
