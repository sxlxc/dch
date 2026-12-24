module

public import DCH.Unified.Merger.MergerReplaceCycle.Sources
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerReplaceCycle.Shared
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace Splice CertRefine
open FingerTree24Mut (Step)
open scoped Classical

variable {a b : Cut} {h f : Rows 10}

variable {d : Directory} {root dir phi key pub u v la lb : ℕ} {I : Inputs} {loc : LocatorTable}
    {p : Point} {side : Bool} {is js : List ℕ} {s : Mem}

theorem pair_of_found (x : Source h root side key u la is)
    (y : Source h root (!side) key v lb js) (dis : List.Disjoint is js)
    (either : pub = u ∨ pub = v)
    (left : Found h root side key u is a) (right : Found h root (!side) key v js b) :
    Pair a b h key pub := by
  have different {i j} (l : i ∈ is) (r : j ∈ js) : i ≠ j :=
    fun e => dis (e ▸ l) r
  have away {i} (m : i ∈ is) : b.parent ≠ i := by
    rcases right.parent with e|k
    · exact fun eq => x.free ((eq.symm.trans e) ▸ m)
    exact (different m k).symm
  have nr : a.parent ≠ b.victim := by
    rcases left.parent with e|k
    · exact fun eq => y.free ((eq.symm.trans e) ▸ right.shell)
    exact different k right.shell
  have ne := different left.shell right.shell
  have slot : a.parent = b.parent → a.field ≠ b.field := by
    intro e eq
    have lk := left.stored.parent
    rw [e,right.stored.parent] at lk
    have hit := left.stored.target
    rw [← Option.some.inj lk,eq,right.stored.target] at hit
    exact ne (Word.ptr.inj hit).symm
  refine ⟨⟨left.stored,right.stored,ne,nr,away left.shell,(different left.cache right.shell).symm,
    slot⟩,left.base,right.base,left.tagged,?_,?_,away left.cache,?_⟩
  · rw [left.slot];cases side <;> split <;> decide
  · rw [right.slot];cases side <;> split <;> decide
  rw [left.victim,right.victim]
  exact either

def enter : Step 16 10 :=
  .seqList [.read 0 0 2,.read 9 0 3,.read 3 0 3,.read 3 0 3]
def park : Step 16 10 := .seq (.copy 10 12) (.copy 11 13)
def locatePair (side : Bool) : CertRefine.Program :=
  .seq 8 (enter.toRoutine 8) (.seq 8 (find (!side)) (.seq 8 (park.toRoutine 8) (find side)))

private theorem enter_runs (route : Route h dir root) (heap : s.heap = h ∪ f)
    (top : s.reg 9 = .ptr dir) (cur : s.reg 0 = .ptr pub)
    (read : ∃ r, h.lookup pub = some r ∧ r 0 = .ptr key) :
    ∃ w, (enter.toRoutine 8).Runs s w 7 s.size ∧ w.heap = s.heap ∧ w.reg 0 = s.reg 0 ∧
      w.reg 1 = s.reg 1 ∧ w.reg 9 = s.reg 9 ∧ w.reg 2 = .ptr key ∧ w.reg 3 = .ptr root := by
  obtain ⟨i,j,x,y,z,l,a,m,b,n,c⟩ := route
  obtain ⟨r,lk,k⟩ := read
  have inc : Seed.Contains h s.heap := fun _ _ rd => by
    rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd),rd]
  let w := (((s.put 2 (.ptr key)).put 3 (.ptr i)).put 3 (.ptr j)).put 3 (.ptr root)
  have ev : enter.exec s = some w := by
    simp +decide [enter,Step.seqList,Step.exec,cur,top,inc _ _ lk,k,inc _ _ l,a,inc _ _ m,b,
      inc _ _ n,c,w,Store.put]
  exact ⟨w,(Step.sound _ _ ev).1,rfl,by simp +decide [w,Store.put]⟩

theorem locatePair_runs (rep : MergerRep d dir I loc phi h) (exposed : p ∈ I.visible)
    (onSide : p ∈ I.side side) (shared : p ∈ I.side (!side)) (heap : s.heap = h ∪ f)
    (top : s.reg 9 = .ptr dir) (cur : s.reg 0 = .ptr (loc.locate p)) :
    ∃ t a b root, (locatePair side).Runs s t
        (7*(I.left.length+I.right.length)+27) s.size ∧
      t.heap = s.heap ∧ t.reg 0 = s.reg 0 ∧ t.reg 1 = s.reg 1 ∧ t.reg 9 = s.reg 9 ∧
      t.reg 3 = .ptr root ∧ Ports t a b ∧ Pair a b h (d.base p) (loc.locate p) ∧
      a.field = (if a.parent = root then Seed.field side else 1) ∧
      b.field = (if b.parent = root then Seed.field (!side) else 1) := by
  have both : ∃ root u v is js, Route h dir root ∧
      Source h root side (d.base p) u (I.side side).length is ∧
      Source h root (!side) (d.base p) v (I.side (!side)).length js ∧ List.Disjoint is js ∧
      (loc.locate p = u ∨ loc.locate p = v) := by
    cases side
    · exact sources rep exposed onSide shared
    obtain ⟨i,x,y,xs,ys,path,l,r,dis,e⟩ := sources rep exposed shared onSide
    exact ⟨i,y,x,ys,xs,path,r,l,dis.symm,e.symm⟩
  obtain ⟨i,x,y,xs,ys,path,l,r,dis,e⟩ := both
  obtain ⟨w,run,hw,c,pack,save,key,ptr⟩ :=
    enter_runs path heap top cur (rep.locator_base p exposed)
  obtain ⟨u,b,scan,keep,right,pa,va⟩ := find_runs r (hw.trans heap) ptr key
  let z := (u.put 12 (.ptr b.parent)).put 13 (.ptr b.victim)
  have moveRun : (park.toRoutine 8).Runs u z 3 u.size :=
    (Step.sound _ _ (by simp +decide [park,Step.exec,pa,va,z,Store.put])).1
  have p3 : z.reg 3 = .ptr i := by
    simp +decide [z,Store.put,keep.2 3 (by decide) (by decide) (by decide),ptr]
  have p2 : z.reg 2 = .ptr (d.base p) := by
    simp +decide [z,Store.put,keep.2 2 (by decide) (by decide) (by decide),key]
  obtain ⟨t,a,scan',keep',left,parent,victim⟩ :=
    find_runs (s:=z) l (keep.1.trans (hw.trans heap)) p3 p2
  have len : (I.side side).length + (I.side (!side)).length =
      I.left.length + I.right.length := by cases side <;> simp [Inputs.side,Nat.add_comm]
  have sz := run.output_size
  have su := scan.output_size
  have uz := moveRun.output_size
  refine ⟨t,a,b,i,(Routine.seq_runs 8 run (Routine.seq_runs 8 scan
    (Routine.seq_runs 8 moveRun scan'))).mono (by omega) (by omega),
    keep'.1.trans (keep.1.trans hw),?_,?_,?_,?_,⟨parent,victim,?_,?_⟩,
    pair_of_found l r dis e left right,left.slot,right.slot⟩
  all_goals rw [keep'.2 _ (by decide) (by decide) (by decide)]
  · simpa +decide [z,Store.put] using (keep.2 0 (by decide) (by decide) (by decide)).trans c
  · simpa +decide [z,Store.put] using (keep.2 1 (by decide) (by decide) (by decide)).trans pack
  · simpa +decide [z,Store.put] using (keep.2 9 (by decide) (by decide) (by decide)).trans save
  · exact p3
  all_goals simp +decide [z,Store.put]

end DCH.Unified.Merger.MergerReplaceCycle.Shared
