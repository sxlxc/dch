module

public import DCH.Parametric.BucketFootprint
public import DCH.IntervalTree.BucketCleanup
import Mathlib.Tactic

/-! Reinsert a complete saved list through the canonical owner of each
member. Credits telescope even when multiple lines target the same resident. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BucketMemory.Native
open PointerMachine HeapFrame Merger.Physical.BridgeCode Parametric Incidence
open Registry.Native (Directory Entry front names Cells)
open scoped Classical

def Pending (point : ℕ→Point) (db : State H) (ids : List ℕ) := Set.InjOn point {j | j∈ids ∨ db.links.actual.owner j≠none}

def relocateCost (cap : ℕ) := SecondaryHeader.epochPrice false cap+208
def relocatePeak (cap : ℕ) (D : Finset ℕ) (m : ℕ→ResidentFleet.Slot) (n : ℕ) :=
  capacity D m+7*n+7+6*cap

theorem replenishLoop_runs (s : Walk.Mem) {hp : VerticalHeap H cost} {c e D page point db m} (entries : List Entry) (ids : List ℕ)
    (old : Joint c e D page point s.heap db.links m) (align : Aligned c page m db) (valid : Valid hp point db)
    (ready : Walk.ready s entries) (cells : Cells c s.heap entries) (order : entries.map Entry.site=ids.map Ref.line)
    (live : ∀i∈ids,Ref.line i∈c.nodes.live) (away : Disjoint (names entries) (area c D m))
    (nodup : ids.Nodup) (fresh : ∀i∈ids,db.links.actual.owner i=none) (unique : Pending point db ids)
    (cap : ℕ) (limit : ∀u,(contents (replenish hp point db ids).ret u).card≤cap) :
    ∃t b k,(Walk.loop (lookupRoute .canonical false)).Runs s t k (overhead s.heap c D m+relocatePeak cap D m ids.length) ∧
      Transition c e D page point s.heap t.heap m b (replenish hp point db ids).ret ∧
      k+ResidentFleet.assets D b≤ResidentFleet.assets D m+ids.length*relocateCost cap+1 := by
  induction entries generalizing s m db ids with
  | nil =>
    cases ids with
    | nil =>
      exact ⟨s,m,1,(Routine.while_done (Walk.test_nil ready)).mono le_rfl (by
        have h : s.size≤_ := old.space;unfold relocatePeak;simp;omega),Transition.id old align,by simp;omega⟩
    | cons => simp at order
  | cons x xs ih =>
    cases ids with
    | nil => simp at order
    | cons i is_ =>
      obtain ⟨eq,order'⟩ := List.cons.inj order
      let a := (Walk.opened s c x xs).base (K:=4)
      let dest := db.links.canonical.owner i
      let next := (BucketMemory.place hp point db i dest).ret
      have absent_ := fresh i List.mem_cons_self
      have uniqueI : UniqueAt point db i := fun j hj h => unique (Or.inr hj) (Or.inl List.mem_cons_self) h
      obtain ⟨v,b,k,one,result_,paid⟩ := relocate_runs a old align valid (live _ List.mem_cons_self) absent_ uniqueI
        (by simp [a,Store.base,Walk.opened,Store.put,eq])
      obtain ⟨z,body,heap,ready'⟩ := Walk.step_runs ready cells one
      have after_ : Transition c e D page point s.heap z.heap m b next := heap ▸ result_
      have room : Registry.Native.Room c dest := old.registry.room .canonical i
      have sizeStep := place_capacity align valid absent_ room after_
      have ok := BucketMemory.place_ok hp point db valid i absent_ dest
      obtain ⟨ne,nd⟩ := List.nodup_cons.mp nodup
      have own := ok.2.2.1
      have unborn (j) (hj : j∈is_) : next.links.actual.owner j=none := by
        change (BucketMemory.place hp point db i dest).ret.links.actual.owner j=_
        rw [own,Function.update_of_ne (fun (e : j=i) => ne (e ▸ hj))];exact fresh _ (.tail _ hj)
      have nextUnique : Pending point next is_ := by
        apply unique.mono
        intro j hj
        rcases hj with hit|stored
        · exact Or.inl (.tail _ hit)
        · by_cases same : j=i
          · exact Or.inl (List.mem_cons.mpr (Or.inl same))
          · change (BucketMemory.place hp point db i dest).ret.links.actual.owner j≠none at stored
            rw [own,Function.update_of_ne same] at stored;exact Or.inr stored
      have subset : names xs⊆names (x::xs) := by simp [names]
      obtain ⟨tail,apart⟩ := Walk.cells_move cells.2 (away.mono_left subset) after_.frame
      obtain ⟨t,w,j,rest,done_,cost'⟩ := ih z is_ after_.joint after_.aligned ok.1 ready' tail order' (fun r hr => live _ (.tail _ hr)) apart nd unborn nextUnique limit
      have all_ := Routine.while_step (Walk.test_cons ready) body rest
      have subj (u) : (contents db u).card≤cap := (Finset.card_le_card ((replenish_ok hp point db valid (i::is_) nodup fresh).2.2.2 u)).trans (limit u)
      have small (u) (hu : Ref.head u∈c.nodes.live) : (m (page u)).image.points.card≤cap := by
        have eq := congrArg Prod.fst (align.slots u hu)
        change (m (page u)).image.points=contents db u at eq;rw [eq];exact subj u
      have bounds : roomCost m page false dest≤SecondaryHeader.epochPrice false cap ∧ roomPeak m page dest≤7+6*cap := by
        cases hd : dest with
        | none => simp [roomCost,roomPeak]
        | some u =>
          have fit := small u (room u hd)
          simp only [roomCost,roomPeak,Option.elim_some,SecondaryHeader.epochPrice,Incremental.ResidentBase.editCost,Bool.false_eq_true,ite_false,Nat.add_zero]
          exact ⟨Nat.mul_le_mul_left _ (Rebuild.logBudget_mono fit),by omega⟩
      have initSize : s.size≤overhead s.heap c D m+capacity D m := old.space
      have localPeak := bounds.2
      change (lookupRoute .canonical false).Runs a v k (s.size+roomPeak m page dest) at one
      have midSize : z.size≤s.size+roomPeak m page dest := body.output_size
      have recPeak := after_.overhead_eq
      refine ⟨t,w,(k+8)+2+j,all_.mono le_rfl ?_,after_.trans done_,?_⟩
      · rw [recPeak]
        change max (max s.size (s.size+roomPeak m page dest)) (max z.size (overhead s.heap c D m+relocatePeak cap D b is_.length))≤
          overhead s.heap c D m+relocatePeak cap D m (i::is_).length
        unfold relocatePeak;simp only [List.length_cons];omega
      · change k+ResidentFleet.assets D b≤ResidentFleet.assets D m+roomCost m page false dest+198 at paid
        have work := bounds.1
        simp only [List.length_cons,Nat.add_one_mul];unfold relocateCost at *;omega

theorem replenishAll_runs (s : Walk.Mem) {hp : VerticalHeap H cost} {c e D page point db m} (entries : List Entry) (ids : List ℕ)
    (old : Joint c e D page point s.heap db.links m) (align : Aligned c page m db) (valid : Valid hp point db)
    (ptr : s.reg 39=front entries) (cells : Cells c s.heap entries) (order : entries.map Entry.site=ids.map Ref.line)
    (live : ∀i∈ids,Ref.line i∈c.nodes.live) (away : Disjoint (names entries) (area c D m))
    (nodup : ids.Nodup) (fresh : ∀i∈ids,db.links.actual.owner i=none) (unique : Pending point db ids)
    (cap : ℕ) (limit : ∀u,(contents (replenish hp point db ids).ret u).card≤cap) :
    ∃t b k,(Walk.program (lookupRoute .canonical false)).Runs s t k (overhead s.heap c D m+relocatePeak cap D m ids.length) ∧
      Transition c e D page point s.heap t.heap m b (replenish hp point db ids).ret ∧
      k+ResidentFleet.assets D b≤ResidentFleet.assets D m+ids.length*relocateCost cap+6 := by
  obtain ⟨a,start,heap,ready⟩ := Walk.intro_runs s ptr
  obtain ⟨t,b,k,run,z,paid⟩ := replenishLoop_runs a entries ids (heap ▸ old) align valid ready (heap ▸ cells)
    order live away nodup fresh unique cap limit
  have room : s.size≤overhead s.heap c D m+relocatePeak cap D m ids.length := by
    have h : s.size≤overhead s.heap c D m+capacity D m := old.space;unfold relocatePeak;omega
  rw [heap] at run
  exact ⟨t,b,5+k,(Routine.seq_runs 42 start run).mono le_rfl (max_eq_right room).le,heap ▸ z,by omega⟩

end DCH.IntervalTree.BucketMemory.Native
