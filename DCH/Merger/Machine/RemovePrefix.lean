module

public import DCH.Merger.Machine.RemovalLayout
public import DCH.Merger.Machine.EditPhases
import Mathlib.Tactic

/-! Execute registration, source routing, neighbor splicing and retirement
in the order used by the general left/right update entries. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.TwoSource
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation SharedHandle.Register
open scoped Classical

def prepareWith (d : Bool) (registration : Fragment) :=
  registration.seq ((spliceF d).seq ((Retire.fragment d).seq (Fragment.straight [.clear 2])))

structure Removal {s m : Memory} {I dir l r A B es d p L xs pkt}
    (data : Native.OpenInput s m xs pkt I dir l r A B es d p L) (old : Cell) (pre post : List Cell)
    (u v n : Memory) (ids : Cell → ℕ) (registration : Fragment := Discovery.program d) : Prop where
  split : cells d A B=pre++old::post
  point : old.point=p
  registered : @Registered s m u I dir l r A B es d p L xs pkt data ids
  spliced : Spliced u v d (headers l r d) (locate es p) old pre post xs
  heap : n.heap=Retire.kept v.heap d (locate es p) old (Retained.opposite d A B old)
  root : n.regs 9=.ptr dir
  clear : n.regs 2=.nil
  remaining : n.regs 7=ptr ((Retained.opposite d A B old).map Cell.base)
  lifespan : ∀ i∈m.heap.keys,i∈n.heap.keys → Lifetime.In (prepareWith d registration) i m n

theorem prepare_from_both {s m u : Memory} {I dir l r A B es d p L xs pkt ids}
    (data : Native.OpenInput s m xs pkt I dir l r A B es d p L)
    (legal : LegalReplace I d p (xs.map Cell.point)) (gone : p∉xs.map Cell.point)
    (registration : Fragment) (grows : PhaseCode.Pass true registration.code) (time : ℕ)
    (first : registration.Runs m u time (m.heap.keys.card+newCount (oldAt I es (cells (!d) A B)) xs))
    (out : Discovery.Registered m u d dir (locate es p) xs (oldAt I es (cells (!d) A B)) ids) :
    ∃ n v old pre post, (prepareWith d registration).Runs m n (time+7*xs.length+47)
       (m.heap.keys.card+newCount (oldAt I es (cells (!d) A B)) xs) ∧
       (registration.seq (spliceF d)).Runs m v (time+7*xs.length+31) (m.heap.keys.card+newCount (oldAt I es (cells (!d) A B)) xs) ∧ Removal data old pre post u v n ids registration := by
  obtain ⟨old,pre,post,pt,part⟩ := partition data.ready legal.present
  let reg : @Registered s m u I dir l r A B es d p L xs pkt data ids := ⟨out,gone⟩
  have hm : old∈cells d A B := part ▸ List.mem_append_right _ List.mem_cons_self
  obtain ⟨b,hand⟩ := reg.source hm pt
  have owner : (owners d old (Retained.opposite d A B old)).atSide d=some old := by cases d <;> rfl
  have phys := (reg.thread d)
  rw [part] at phys
  obtain ⟨v,second,splice_⟩ := splice_run reg.directory hand.toFields owner out.handleArg out.directory out.packetArg phys
    (out.patch.chain data.chain) (packet_apart data part)
  let other := Retained.opposite d A B old
  have fields : Fields v.heap (locate es p) b (owners d old other) := by
    have live := Retained.read_live (data.ready.indexed.refs p (pt ▸ List.mem_map_of_mem (f:=Cell.point) (Retained.side_in hm))).2.2.1
    have no := outside_packet (data:=data) live
    exact ⟨(splice_.field _ 0 (.inr (by decide)) (.inr (by decide)) (.inr (by decide))).trans hand.primary,fun t =>
      (splice_.field _ _ (.inr (by cases t <;> decide)) (.inl no) (.inr (by cases t <;> decide))).trans (hand.shell t)⟩
  have sep : locate es p≠old.addr := fun eq => data.ready.indexed.separate _
    (pt ▸ List.mem_map_of_mem (f:=Cell.point) (Retained.side_in hm)) (eq ▸ List.mem_map_of_mem (f:=Cell.addr) (Retained.side_in hm))
  have opp (y : Cell) (hy : other=some y) : HasPayload v.heap y ∧ y.addr≠old.addr := by
    have h : (owners d old other).atSide (!d)=some y := by cases d <;> exact hy
    exact ⟨splice_.payload _ (hand.rows _ _ h).2,Retained.other_apart data.ready hm hy⟩
  obtain ⟨k,third,hk,spent,r0,r9,r7⟩ := Retire.run d v (locate es p) old other b splice_.handle fields
    (splice_.payload _ (hand.rows d _ owner).2) sep opp
  let n := k.set 2 .nil
  have last : (Fragment.straight [.clear 2]).Runs k n 2 k.heap.keys.card := by
    simpa [Op.allocations] using Fragment.straight_run (m:=k) (n:=n) (ops:=[.clear 2]) rfl
  have walk := Fragment.join first (Fragment.join second (Fragment.join third last))
  have sz := out.size
  have sz' := congrArg Finset.card splice_.keys
  have root : n.regs 9=.ptr dir := by simpa [n,Memory.set,Function.update] using r9.trans (splice_.directory.trans out.directory)
  refine ⟨n,v,old,pre,post,walk.weaken (by omega) ?_,(Fragment.join first second).weaken (by omega) ?_,part,pt,reg,splice_,hk,root,by simp [n,Memory.set],by simpa [n,Memory.set,Function.update] using r7,?_⟩
  · simp only [max_le_iff];omega
  · simp only [max_le_iff];omega
  · intro i oldKey keptKey
    have a := Lifetime.growth grows first oldKey
    have b := Lifetime.growth (PhaseCode.splice d true) second a.last
    have c := Lifetime.shrink (PhaseCode.retire d) third keptKey
    have final := Lifetime.growth (PhaseCode.straight (g:=true) (ops:=[.clear 2]) rfl) last c.last
    exact Lifetime.seq a (Lifetime.seq b (Lifetime.seq c final))

theorem prepare_from {s m u : Memory} {I dir l r A B es d p L xs pkt ids}
    (data : Native.OpenInput s m xs pkt I dir l r A B es d p L)
    (legal : LegalReplace I d p (xs.map Cell.point)) (gone : p∉xs.map Cell.point)
    (registration : Fragment) (grows : PhaseCode.Pass true registration.code) (time : ℕ)
    (first : registration.Runs m u time (m.heap.keys.card+newCount (oldAt I es (cells (!d) A B)) xs))
    (out : Discovery.Registered m u d dir (locate es p) xs (oldAt I es (cells (!d) A B)) ids) :
    ∃ n v old pre post, (prepareWith d registration).Runs m n (time+7*xs.length+47)
       (m.heap.keys.card+newCount (oldAt I es (cells (!d) A B)) xs) ∧ Removal data old pre post u v n ids registration := by
  obtain ⟨n,v,old,pre,post,both,_,data'⟩ := prepare_from_both data legal gone registration grows time first out
  exact ⟨n,v,old,pre,post,both,data'⟩

theorem prepare_run {s m : Memory} {I dir l r A B es d p L xs pkt}
    (data : Native.Input s m xs pkt I dir l r A B es d p L)
    (legal : LegalReplace I d p (xs.map Cell.point)) (gone : p∉xs.map Cell.point) :
    ∃ n u v ids old pre post, (prepareRemove d).Runs m n (45*xs.length+6*(if xs=[] then 0 else (cells (!d) A B).length)+65)
       (m.heap.keys.card+newCount (oldAt I es (cells (!d) A B)) xs) ∧ Removal data.openInput old pre post u v n ids := by
  obtain ⟨u,ids,tail,_,empty,first,out⟩ := Discovery.run data.ready d p xs legal gone data.ext data.fresh data.chain data.arg data.head data.root
  obtain ⟨n,v,old,pre,post,run,done_⟩ := prepare_from data.openInput legal gone _ (PhaseCode.discovery d) _ first out
  have work : (cells (!d) A B).length-tail.length≤(if xs=[] then 0 else (cells (!d) A B).length) := by
    split <;> rename_i h
    · rw [empty h];simp
    · omega
  exact ⟨n,u,v,ids,old,pre,post,run.weaken (by omega) le_rfl,done_⟩

end DCH.Merger.Physical.TwoSource
