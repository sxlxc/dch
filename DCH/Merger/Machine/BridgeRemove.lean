module

public import DCH.Merger.Machine.BridgeResidentArcs

/-! Read both mixed arcs incident on a removed pivot and materialize the
two bypass tables before the source splice. The caller supplies the
persistent merger image and the pivot shell. The incidence packet,
saved rows, keys and search separation are derived from that image. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.Capture
open PointerMachine FingerTree.Code SourceSplice BypassTable
open Publish (Allocated)
open scoped Classical

def removeBridges (d : Bool) : Routine R F := .seq 5 (openSlots.code 5) (capture d)
def removeCost (d : Bool) := openSlots.cost+1+(clearBanks.cost+1+passCost d stages)

theorem remove_from_atlas_all {I : Inputs} {v : SpliceView} {fresh : List Point} {d : Bool}
    (legal : LegalReplace I d v.old fresh)
    (edit : v.Valid (I.side d).toFinset ((I.replace d v.old fresh).side d).toFinset)
    (s : Mem) (xs : Bool→List Cell) (roots : Bool→ℕ) (threads : ∀ g,Thread s.heap (roots g) (xs g))
    (points : ∀ g,(xs g).map Cell.point=UpperChain (I.side g).toFinset)
    (A : Atlas I xs) (loc : Point→ℕ) (room : Point→Bool→ℕ) (stored : A.Stored s.heap loc room)
    (p : Cell) (old : p.point=v.old) (pre post newCells : List Cell) (cut : xs d=pre++p::post)
    (pivot : s.reg 0=.ptr p.addr) (nul : s.reg 5=.nil) :
    ∃ (P : SeedPacket (I.side d).toFinset (I.side (!d)).toFinset v.old)
      (t : Mem) (ids : List ℕ) (bank : Bool→List Saved),
      (removeBridges d).Runs s t (removeCost d) (s.size+4) ∧ Allocated s.heap t.heap ids ∧ ids.length≤4 ∧
      (∀ g,SavedRows t g (patched xs d pre newCells post g) (bank g)) ∧
      (∀ g,savedPairs (bank g)=P.pairs v d g) ∧ (∀g,∀e∈bank g,e.row∈ids) ∧ (bankIds bank).Perm ids ∧
      (∀ l,t.reg (reg l)=slot (descriptor (A.data p.point l) (room p.point l))) ∧
      ∀ k,kept k → k∉[30,38,39] → t.reg k=s.reg k := by
  have m : p∈xs d := cut ▸ List.mem_append_right _ List.mem_cons_self
  let rs := fun l => descriptor (A.data p.point l) (room p.point l)
  have packet : ∃ (seeds : Bool→Option (IncidentSeed (I.side d).toFinset (I.side (!d)).toFinset v.old))
      (P : SeedPacket (I.side d).toFinset (I.side (!d)).toFinset v.old),
      (∀ u,u∈P.rows ↔ ∃ l,seeds l=some u) ∧ ∀ l,slotMatches l (rs l) (seeds l) := by
    rw [←old]
    obtain ⟨P,represented,shape⟩ := A.packet d p m (old ▸ List.mem_toFinset.mpr legal.present)
    exact ⟨A.seedAt d p m,P,represented,fun l => shape l _⟩
  obtain ⟨seeds,P,represented,shape⟩ := packet
  have rows := stored.slots d p m
  obtain ⟨u,open_,hu,ports,frame_⟩ := open_slots s p _ _ _ rows pivot (stored.backlink d p m) nul
  have members (l) (r) (h : r∈rs l) : r.edited∈xs d ∧ r.fixed∈xs (!d) ∧ r.contact∈xs (!d) := by
    obtain ⟨x,hx,rfl⟩ := Option.mem_map.mp h
    exact A.members d p m l x hx
  have stored' (l) (r) (h : r∈rs l) : r.Stored u.heap := by
    obtain ⟨x,hx,rfl⟩ := Option.mem_map.mp h
    exact hu ▸ rows.used l x hx
  obtain ⟨t,ids,bank,run,al,count,alive,keys,homes,all_,same⟩ := captured_tables_all legal edit P seeds represented u xs roots
    (fun g => hu ▸ threads g) points p old pre post newCells cut rs shape members stored'
    ((frame_ 0 (by decide)).trans pivot) ((frame_ 5 (by decide)).trans nul) ports
  have size : u.size=s.size := congrArg (fun h => h.keys.card) hu
  exact ⟨P,t,ids,bank,(Routine.seq_runs 5 (Script.sound _ 5 open_).1 run).mono le_rfl
    (by rw [size];omega),hu ▸ al,count,alive,keys,homes,all_,fun l => (same _ (by unfold kept reg;cases l <;> decide)).trans (ports l),fun k safe far => (same k safe).trans (frame_ k far)⟩

theorem remove_from_atlas {I : Inputs} {v : SpliceView} {fresh : List Point} {d : Bool}
    (legal : LegalReplace I d v.old fresh)
    (edit : v.Valid (I.side d).toFinset ((I.replace d v.old fresh).side d).toFinset)
    (s : Mem) (xs : Bool→List Cell) (roots : Bool→ℕ) (threads : ∀ g,Thread s.heap (roots g) (xs g))
    (points : ∀ g,(xs g).map Cell.point=UpperChain (I.side g).toFinset)
    (A : Atlas I xs) (loc : Point→ℕ) (room : Point→Bool→ℕ) (stored : A.Stored s.heap loc room)
    (p : Cell) (old : p.point=v.old) (pre post newCells : List Cell) (cut : xs d=pre++p::post)
    (pivot : s.reg 0=.ptr p.addr) (nul : s.reg 5=.nil) :
    ∃ (P : SeedPacket (I.side d).toFinset (I.side (!d)).toFinset v.old)
      (t : Mem) (ids : List ℕ) (bank : Bool→List Saved),
      (removeBridges d).Runs s t (removeCost d) (s.size+4) ∧ Allocated s.heap t.heap ids ∧ ids.length≤4 ∧
      (∀ g,SavedRows t g (patched xs d pre newCells post g) (bank g)) ∧
      (∀ g,savedPairs (bank g)=P.pairs v d g) ∧ (∀g,∀e∈bank g,e.row∈ids) ∧
      ∀ k,kept k → k∉[30,38,39] → t.reg k=s.reg k := by
  obtain ⟨P,t,ids,bank,run,al,count,alive,keys,homes,_,_,keep⟩ := remove_from_atlas_all legal edit s xs roots threads points A loc room stored p old pre post newCells cut pivot nul
  exact ⟨P,t,ids,bank,run,al,count,alive,keys,homes,keep⟩

end DCH.Merger.Physical.BridgeCode.Capture
