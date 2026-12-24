module

public import DCH.Merger.Machine.BridgeClearSlots
public import DCH.Merger.Machine.BridgeBypassRelease

/-! The full removal prefix captures all bypass addresses and invalidates
both ends of every cut mixed edge. The four bounded directory heads are
ready for FindBridge and subsequent reclamation. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.Capture
open PointerMachine FingerTree.Code SourceSplice
open Publish (Allocated)
open scoped Classical

theorem Atlas.purge_input {I xs} (A : Atlas I xs) {h loc room} (stored : A.Stored h loc room) {p : Cell} {d}
    (member : p∈xs d) (l : Bool) : PurgeInput h loc room p.point l (A.data p.point l) := by
  let own := stored.slots d p member
  refine ⟨fun x m => (own.used l x m).target,?_,?_,(own.room rfl rfl).resident l⟩
  · intro x m;exact stored.backlink (!d) x.contact (A.members d p member l x m).2.2
  · intro x m;exact (stored.slots (!d) x.contact (A.members d p member l x m).2.2).room rfl rfl

private theorem old_live {h k ids} (al : Allocated h k ids) {i : ℕ} (m : i∈h.keys) : i∈k.keys := by
  obtain ⟨r,had⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp m)
  exact Finmap.mem_of_lookup_eq_some (al.lookup had)

theorem PurgeInput.lift {h loc room p l raw} (v : PurgeInput h loc room p l raw) {k ids} (al : Allocated h k ids) : PurgeInput k loc room p l raw :=
  ⟨fun x m => allocated_read al (v.row x m),fun x m => allocated_read al (v.back x m),
    fun x m => let r := v.remote x m
      ⟨allocated_read al r.first,allocated_read al r.second,fun b => old_live al (r.resident b)⟩,old_live al v.resident⟩

theorem touched_old {h loc room p raw} (input : ∀ l,PurgeInput h loc room p l (raw l)) {i} (m : i∈touched p room raw) : i∈h.keys :=
  (List.mem_append.mp m).elim ((input false).live i) ((input true).live i)

theorem touched_room {room p raw i} (m : i∈touched p room raw) : ∃ q l,room q l=i := by
  have one (l : Bool) (m : i∈addresses l p room (raw l)) : ∃ q l,room q l=i := by
    cases h : raw l with
    | none => simp [addresses,h] at m
    | some r =>
      simp only [addresses,h,Option.map_some,Option.getD_some,List.mem_cons,List.not_mem_nil,or_false] at m
      exact m.elim (fun same => ⟨_,_,same.symm⟩) (fun same => ⟨_,_,same.symm⟩)
  exact (List.mem_append.mp m).elim (one false) (one true)

private theorem data_kept {h ids} (resident : ∀ i∈ids,i∈h.keys) {c : Cell} (old : HasPayload h c)
    (shell : c.addr∉ids) (base : c.base∉ids) : HasPayload (unmark h ids) c := by
  obtain ⟨back,row,lk,x,y⟩ := old
  have one : read (unmark h ids) c.base 0=some (.scalar c.point.1) := by rw [unmark_read resident];simp [base,FingerTree.Code.read,lk,x]
  have two : read (unmark h ids) c.base 1=some (.scalar c.point.2) := by rw [unmark_read resident];simp [base,FingerTree.Code.read,lk,y]
  obtain ⟨r,found,rx⟩ := fetch one
  exact ⟨by simpa only [unmark_read resident,shell,false_and,ite_false] using back,r,found,rx,by simpa only [FingerTree.Code.read,found,Option.map_some,Option.some.injEq] using two⟩

theorem directories_kept {h ids} (resident : ∀ i∈ids,i∈h.keys) {as : List Arc} (old : Directory h as)
    (away : ∀ a∈as,a.row∉ids ∧ a.destination.addr∉ids ∧ a.destination.base∉ids) : Directory (unmark h ids) as := by
  induction old with
  | nil => exact .nil
  | cons a as src dst nxt pay _ ih =>
    let safe := away a List.mem_cons_self
    exact .cons a as (by simpa [unmark_read resident,safe.1] using src) (by simpa [unmark_read resident,safe.1] using dst)
      (by simpa [unmark_read resident,safe.1] using nxt) (data_kept resident pay safe.2.1 safe.2.2) (ih (fun x m => away x (.tail _ m)))

def removeAndPurge (d : Bool) : Routine R F := .seq 5 (removeBridges d) (purge.code 5)

theorem remove_and_purge {I : Inputs} {v : SpliceView} {fresh : List Point} {d : Bool}
    (legal : LegalReplace I d v.old fresh) (edit : v.Valid (I.side d).toFinset ((I.replace d v.old fresh).side d).toFinset)
    (s : Mem) (xs : Bool→List Cell) (roots : Bool→ℕ) (threads : ∀ g,Thread s.heap (roots g) (xs g))
    (points : ∀ g,(xs g).map Cell.point=UpperChain (I.side g).toFinset)
    (A : Atlas I xs) (loc : Point→ℕ) (room : Point→Bool→ℕ) (stored : A.Stored s.heap loc room)
    (p : Cell) (old : p.point=v.old) (pre post newCells : List Cell) (cut : xs d=pre++p::post)
    (private_ : ∀ g,∀ c∈patched xs d pre newCells post g,∀ q l,c.addr≠room q l ∧ c.base≠room q l)
    (pivot : s.reg 0=.ptr p.addr) (nul : s.reg 5=.nil) :
    let edits := touched p.point room (A.data p.point)
    ∃ (P : SeedPacket (I.side d).toFinset (I.side (!d)).toFinset v.old)
      (t : Mem) (captured : Storage) (ids : List ℕ) (bank : Bool→List Saved),
      (removeAndPurge d).Runs s t (removeCost d+1+purge.cost) (s.size+4) ∧
      Allocated s.heap captured ids ∧ ids.length≤4 ∧ (bankIds bank).Perm ids ∧ t.heap=unmark captured edits ∧
      (∀ j f,read t.heap j f=if j∈edits ∧ f=0 then some .nil else read captured j f) ∧
      (∀ g,SavedRows t g (patched xs d pre newCells post g) (bank g)) ∧
      (∀ g,savedPairs (bank g)=P.pairs v d g) ∧ ∀ k,kept k → k∉[30,32,33,34,38,39] → t.reg k=s.reg k := by
  let edits := touched p.point room (A.data p.point)
  obtain ⟨P,u,ids,bank,cap,al,len,alive,keys,homes,all_,ports,held⟩ :=
    remove_from_atlas_all legal edit s xs roots threads points A loc room stored p old pre post newCells cut pivot nul
  have oldIn (l : Bool) := A.purge_input stored (cut ▸ List.mem_append_right pre List.mem_cons_self) l
  have input (l : Bool) := (oldIn l).lift al
  have before : ∀ j∈edits,j∈s.heap.keys := fun _ mem => touched_old oldIn mem
  have live : ∀ j∈edits,j∈u.heap.keys := fun _ mem => touched_old input mem
  obtain ⟨t,clear_,write,regs⟩ := purge_run u p.point (A.data p.point) loc room input ports ((held 5 (by unfold kept;decide) (by decide)).trans nul)
  have size : u.size=s.size+ids.length := al.size
  refine ⟨P,t,u.heap,ids,bank,(Routine.seq_runs 5 cap clear_).mono le_rfl (by rw [size];omega),al,len,all_,write,
    fun j f => write ▸ unmark_read live j f,?_,keys,?_⟩
  · intro g;let b := alive g
    refine ⟨b.fits,b.live,b.sep,fun f => write ▸ directories_kept live (b.rows f) ?_,fun f => (regs _ (by cases g <;> cases f <;> decide)).trans (b.heads f)⟩
    intro a m
    obtain ⟨r,member,rfl⟩ := List.mem_map.mp m
    have mr := (List.mem_filter.mp member).1
    have id := homes g r mr
    have unique : r.row∉edits := by
      intro me
      have rem : (eraseAll u.heap ids).lookup r.row=none := by simp [eraseAll_lookup,id]
      rw [show eraseAll u.heap ids=s.heap from al.erase] at rem
      exact Finmap.lookup_eq_none.mp rem (Finmap.mem_keys.mp (before _ me))
    have other (a : ℕ) (separate : ∀ q l,a≠room q l) : a∉edits := by
      intro me;obtain ⟨q,l,rl⟩ := touched_room me;exact separate q l rl.symm
    exact ⟨unique,other _ (fun q l => (private_ g r.dest (b.live r mr).2 q l).1),
      other _ (fun q l => (private_ g r.dest (b.live r mr).2 q l).2)⟩
  · intro k safe x;simp only [List.mem_cons,not_or] at x
    exact (regs _ (by simp [x])).trans (held k safe (by simp [x]))

end DCH.Merger.Physical.BridgeCode.Capture
