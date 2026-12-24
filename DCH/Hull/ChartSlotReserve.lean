module

public import DCH.Hull.ChartSlotPack
import Mathlib.Tactic

/-! Reserve finitely many fresh rows and add each to the private
release list in register fifteen. This is code generation over a
fixed list of registers, independent of the data. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
open PointerMachine HeapFrame
open Merger.Physical.BridgeCode (Script Atom ops)
open scoped Classical

variable {m k frame : Rows 6}

def attach (d : Reg) : Text := ops [.write d 5 15,.assignment (.copy d 15)]

def one (d : Reg) : Program :=
  .seq 0 (Arena.blankPtr (R:=12) (F:=4) d) ((attach d).code 0)

def blank (old : Word) : Row := Function.update (fun _ => .nil) 5 old

theorem one_runs (s : Work) (d : Reg) (ne : d≠15) (eq : s.heap=m ∪ frame)
    (dis : m.Disjoint frame) (release : Release m (s.reg 15)) :
    ∃t k i,(one d).Runs s t 6 (s.size+1) ∧ t.heap=k ∪ frame ∧ k.Disjoint frame ∧
      Release k (t.reg 15) ∧ i∉m ∧ k=m.insert i (blank (s.reg 15)) ∧
      t.reg d=.ptr i ∧ ∀r,r≠d → r≠15 → t.reg r=s.reg r := by
  let i := s.heap.keys.sup Nat.succ
  let u : Work := ⟨Function.update s.reg d (.ptr i),s.heap.insert i (fun _ => .nil)⟩
  let k := m.insert i (blank (s.reg 15))
  let t : Work := ⟨Function.update u.reg 15 (.ptr i),k ∪ frame⟩
  have fresh : i∉s.heap := fun hit => Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ) hit)
  rw [eq,Finmap.mem_union,not_or] at fresh
  have alloc : (Arena.blankPtr (R:=12) (F:=4) d).Runs s u 1 (s.size+1) :=
    Arena.blankPtr_runs s d
  have ev : (attach d).exec u=some t := by
    simp [attach,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,t,u,k,blank,
      Function.update_of_ne ne.symm,eq,Finmap.insert_union]
  refine ⟨t,k,i,(Routine.seq_runs 0 alloc ((attach d).sound 0 ev).1).mono le_rfl
    (max_le le_rfl alloc.output_size),rfl,?_,?_,fresh.1,rfl,?_,?_⟩
  · intro a ha
    rcases Finmap.mem_insert.mp ha with rfl|h
    · exact fresh.2
    · exact dis _ h
  · obtain ⟨xs,spine,nd,cover,head⟩ := release
    have miss : i∉xs := fun hit => fresh.1 (show i∈m.keys from cover ▸ List.mem_toFinset.mpr hit)
    refine ⟨i::xs,⟨⟨_,Finmap.lookup_insert _,head⟩,?_⟩,List.nodup_cons.mpr ⟨miss,nd⟩,?_,rfl⟩
    · clear cover head nd
      induction xs with
      | nil => trivial
      | cons a xs ih =>
        obtain ⟨⟨r,rd,link⟩,rest⟩ := spine
        have diff : a≠i := fun e => miss (e ▸ List.mem_cons_self)
        exact ⟨⟨_,(Finmap.lookup_insert_of_ne _ diff).trans rd,link⟩,
          ih rest (fun h => miss (.tail _ h))⟩
    · rw [List.toFinset_cons,cover]
      ext;simp [k,Finmap.mem_keys]
  · simp [t,u,Function.update_of_ne ne]
  · intro r a b
    simp [t,u,Function.update_of_ne a,Function.update_of_ne b]

def reserve : List Reg → Program
  | [] => .skip ..
  | d::ds => .seq 0 (one d) (reserve ds)

structure Reserved (s t : Work) (m k : Rows 6) (ds : List Reg) (name : Reg → ℕ) : Prop where
  release : Release k (t.reg 15)
  space : k.keys.card=m.keys.card+ds.length
  keep : ∀i∈m,k.lookup i=m.lookup i
  live : ∀d∈ds,name d∈k
  fresh : ∀d∈ds,name d∉m
  unique : Set.InjOn name {d | d∈ds}
  output : ∀d∈ds,t.reg d=.ptr (name d)
  held : ∀r,r∉ds → r≠15 → t.reg r=s.reg r

theorem reserve_runs (ds : List Reg) (s : Work) (nd : ds.Nodup) (free : (15:Reg)∉ds)
    (eq : s.heap=m ∪ frame) (dis : m.Disjoint frame) (release : Release m (s.reg 15)) :
    ∃t k name,(reserve ds).Runs s t (7*ds.length) (s.size+ds.length) ∧
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧ Reserved s t m k ds name := by
  induction ds generalizing s m with
  | nil =>
    refine ⟨s,m,fun _ => 0,Routine.skip_runs s,eq,dis,release,rfl,
      fun _ _ => rfl,?_,?_,?_,?_,fun _ _ _ => rfl⟩ <;> simp [Set.InjOn]
  | cons d ds ih =>
    obtain ⟨notIn,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨neq,miss⟩ := not_or.mp (mt List.mem_cons.mpr free)
    obtain ⟨u,w,i,alloc,heap,away,head,fresh,fields,ptr,keep⟩ :=
      one_runs s d (Ne.symm neq) eq dis release
    obtain ⟨t,k,name,rest,union,end_,ok⟩ := ih u tail miss heap away head
    have live : i∈w := fields.symm ▸ Finmap.mem_insert.mpr (.inl rfl)
    have old (j) (hit : j∈m) : j∈w := fields.symm ▸ Finmap.mem_insert.mpr (.inr hit)
    have sep (r) (hr : r∈ds) : name r≠i := fun e => ok.fresh r hr (e.symm ▸ live)
    have changed (r) (hr : r∈ds) : Function.update name d i r=name r :=
      Function.update_of_ne (fun e : r=d => notIn (e ▸ hr)) ..
    refine ⟨t,k,Function.update name d i,(Routine.seq_runs 0 alloc rest).mono
      (by rw [List.length_cons];omega)
      (by have := alloc.output_size;rw [List.length_cons];omega),union,end_,ok.release,?_,?_,
      ?_,?_,?_,?_,?_⟩
    · have keys : w.keys=insert i m.keys := by rw [fields];ext;simp [Finmap.mem_keys]
      rw [ok.space,keys,Finset.card_insert_of_notMem fresh,List.length_cons];omega
    · intro j hj
      rw [ok.keep j (old j hj),fields]
      exact Finmap.lookup_insert_of_ne _ (fun e => fresh (e ▸ hj))
    · intro r hr
      rcases List.mem_cons.mp hr with rfl|mem
      · rw [Function.update_self,Finmap.mem_iff,ok.keep _ live]
        exact Finmap.mem_iff.mp live
      · rw [changed _ mem];exact ok.live r mem
    · intro r hr
      rcases List.mem_cons.mp hr with rfl|mem
      · rw [Function.update_self];exact fresh
      · rw [changed _ mem];exact fun h => ok.fresh _ mem (old _ h)
    · intro a ha b hb same
      rcases List.mem_cons.mp ha with rfl|aa
      · rcases List.mem_cons.mp hb with rfl|hb
        · rfl
        · rw [Function.update_self,changed _ hb] at same
          exact (sep b hb same.symm).elim
      · rcases List.mem_cons.mp hb with rfl|hb
        · rw [Function.update_self,changed _ aa] at same
          exact (sep _ aa same).elim
        · rw [changed _ aa,changed _ hb] at same
          exact ok.unique aa hb same
    · intro r hr
      rcases List.mem_cons.mp hr with rfl|mem
      · rw [Function.update_self,ok.held _ notIn (Ne.symm neq),ptr]
      · rw [changed _ mem];exact ok.output _ mem
    · intro r hr ne
      obtain ⟨other,absent⟩ := not_or.mp (mt List.mem_cons.mpr hr)
      exact (ok.held _ absent ne).trans (keep _ other ne)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
