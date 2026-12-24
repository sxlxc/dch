module
public import DCH.Unified.Merger.PhysMergerFinal.BackChain.SlabFootprint
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack.Slab
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate
open TieBookWrapper (Heap)
open PhysMergerFinal.BackChain
open scoped Classical

def Plan.writeRows (p : Plan) : Finset ℕ :=
  (p.hook.root :: (p.hook.pre.toList ++ p.hook.post.toList ++
    p.stop.toList ++ p.vs.map Loc.addr)).toFinset

private theorem trace_off {b : Bool} {vs : List Loc} {cs : List Cut} {ws : Mark.Writes}
    (tr : Mark.Trace b vs cs ws) {i : ℕ} (off : i ∉ vs.map Loc.addr) :
    i ∉ Mark.keys ws := by
  induction tr with
  | done => simp [Mark.keys]
  | skip _ _ ih | enter _ _ ih | leave _ _ ih =>
    exact ih (fun m => off (List.mem_cons_of_mem _ m))
  | @mark v vs c cs ws _ _ ih =>
    have head : i ≠ v.addr := fun eq => off (by simp [eq])
    have tail := ih (fun m => off (List.mem_cons_of_mem _ m))
    exact fun m => (List.mem_cons.mp m).elim head tail

private theorem hook_off {e : Hook} {i : ℕ} {cs : List Cut} (j : Fin 10) (h : Heap)
    (pre : e.pre ≠ some i) (post : e.post ≠ some i) (root : e.root ≠ i)
    (cuts : i ∉ cs.map Cut.addr) : (e.result j cs h).lookup i = h.lookup i := by
  have head : (cs.map Cut.addr).head? ≠ some i := fun eq => cuts (List.mem_of_mem_head? eq)
  have last : tail cs none ≠ some i := by
    intro eq
    exact cuts (List.mem_of_getLast? (by simpa [tail] using eq))
  rw [Hook.result, updField_lookup_ne _ _ post, updField_lookup_ne _ _ head, Hook.forward]
  cases eq : e.pre with
  | none => rw [updField_lookup_ne _ _ (by simpa using root),updField_lookup_ne _ _ last]
  | some n =>
    have ne : some n ≠ some i := eq ▸ pre
    rw [updField_lookup_ne _ _ ne,updField_lookup_ne _ _ last]

/-- All other live payload rows survive publication, including when the
allocator reuses addresses released by the slab's destructor. -/
theorem Result.agrees {p : Plan} {j : Fin 10} {f h : Heap} (out : Result p j f h)
    {xs : Finset ℕ} (live : xs ⊆ f.keys) (sep : Disjoint xs p.writeRows) :
    Agrees f h xs := by
  obtain ⟨g,pub,hp⟩ := out.output
  obtain ⟨b,cs,ws,apart,tape,_,_,tr,rfl⟩ := pub.parts
  intro i m
  have off := fun n => Finset.disjoint_left.mp sep m n
  have root : p.hook.root ≠ i := fun e => off (by simp [Plan.writeRows,e])
  have pre : p.hook.pre ≠ some i := fun e => off (by simp [Plan.writeRows,e])
  have post : p.hook.post ≠ some i := fun e => off (by simp [Plan.writeRows,e])
  have stop : p.stop ≠ some i := fun e => off (by simp [Plan.writeRows,e])
  have lane : i ∉ p.vs.map Loc.addr := fun e => off (by simp [Plan.writeRows,e])
  have bOff : i ∉ b := fun mem => apart _ mem (Finmap.mem_keys.mp (live m))
  have cuts : i ∉ cs.map Cut.addr := by
    intro e
    apply bOff
    rw [← Finmap.mem_keys,tape.keys]
    exact List.mem_toFinset.mpr ((Cut.addr_sub _).subset e)
  rw [hp,updField_lookup_ne _ _ stop,hook_off _ _ pre post root cuts,
    Mark.away (trace_off tr lane),Finmap.lookup_union_right bOff,clear_away lane]

#print axioms Result.agrees

end DCH.Unified.Merger.DisjointCoreBack.Slab
