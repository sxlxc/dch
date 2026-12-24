module

public import DCH.Merger.Machine.EventPacket
import Mathlib.Tactic

/-! Allocate geometric event records and initialize both orientations on
the same maintained visible threads. The second pass preserves every
written pointer from the first. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.NativePartners
open Set Overlay EventLinks PointerMachine FingerTree.Code FingerTree.Code.Flow
open scoped Classical

def enter (h : Storage) (event vertex : Word) : Memory :=
  ⟨Function.update (Function.update (fun _ => .nil) 0 event) 1 vertex,h⟩

def Linked (h : Storage) (loc : Point → ℕ) (S T : Finset Point) (rev : Bool) (i : ℕ) (z : Tagged) :=
  ∃ l r : Point, Adjacent (upperVertices (S ∪ T : Finset Point)) l r ∧ Mixed S T l r ∧ z.tag.InSpan l r z.point.1 ∧
    Incidence.Written h (i,if rev then (.ptr (loc r),.ptr (loc l)) else (.ptr (loc l),.ptr (loc r)))

theorem pass_stream {S T : Finset Point} (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (rev : Bool) (h : Storage) (loc : Point → ℕ) (xs : List Cell) (forward : Chain h 5 xs) (back : Chain h 7 xs.reverse)
    (points : xs.map Cell.point=UpperChain (S∪T)) (ids : ∀ q ∈ xs, loc q.point=q.addr) :
    let zs := EventLinks.direction (UpperChain S) (UpperChain T) rev
    let pk := EventPacket.pack rev h zs
    let entry := enter pk.heap pk.head (if rev then head xs.reverse else head xs)
    ∃ n : Memory, ∃ c : (machine (ShellIncidence.bytecode rev)).Call (ShellIncidence.At rev 0 entry) (ShellIncidence.At rev 5 n),
      c.time ≤ 12*(zs.length+xs.length)+1 ∧ c.space ≤ h.keys.card+zs.length ∧
      n.heap.keys.card=h.keys.card+zs.length ∧ Extends h n.heap ∧
      Incidence.Stream n.heap (EventPacket.slots rev pk.events) ∧
      ∀ z ∈ zs, ∃ i, (i,z) ∈ pk.events ∧ Linked n.heap loc S T rev i z := by
  let zs := EventLinks.direction (UpperChain S) (UpperChain T) rev
  let pk := EventPacket.pack rev h zs
  let m := enter pk.heap pk.head (if rev then head xs.reverse else head xs)
  have model := EventPacket.correct rev h zs
  change EventPacket.Correct h rev zs pk at model
  obtain ⟨n,c,t,s,k,fr,all_⟩ := ShellIncidence.initialize_native gp dis rev loc xs m (model.old.chain forward)
    (model.old.chain back) points ids pk.events model.items model.distinct model.chain
    (by simpa [m,enter,Function.update,EventPacket.slots] using model.first) (by simp [m,enter]) (by simp [m,enter,Function.update]) (by simp [m,enter,Function.update])
  have ex := EventPacket.extends_after model.old (es:=EventPacket.slots rev pk.events) (by
    simpa [EventPacket.slots,List.map_map,Function.comp_def] using model.privateRows) fr
  have len : pk.events.length=zs.length := by simpa using congrArg List.length model.items
  refine ⟨n,c,by simpa only [len] using t,?_,?_,ex,?_,?_⟩
  · exact s.trans model.size.le
  · exact (congrArg Finset.card k).trans model.size
  · exact fr.stream _ model.chain
  · intro z hz
    obtain ⟨⟨i,w⟩,hw,rfl⟩ := List.mem_map.mp (model.items ▸ hz : z ∈ pk.events.map Prod.snd)
    exact ⟨i,hw,all_ i w hw⟩

theorem pass {S T : Finset Point} (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (rev : Bool) (h : Storage) (loc : Point → ℕ) (xs : List Cell) (forward : Chain h 5 xs) (back : Chain h 7 xs.reverse)
    (points : xs.map Cell.point=UpperChain (S∪T)) (ids : ∀ q ∈ xs, loc q.point=q.addr) :
    let zs := EventLinks.direction (UpperChain S) (UpperChain T) rev
    let pk := EventPacket.pack rev h zs
    let entry := enter pk.heap pk.head (if rev then head xs.reverse else head xs)
    ∃ n : Memory, ∃ c : (machine (ShellIncidence.bytecode rev)).Call (ShellIncidence.At rev 0 entry) (ShellIncidence.At rev 5 n),
      c.time ≤ 12*(zs.length+xs.length)+1 ∧ c.space ≤ h.keys.card+zs.length ∧
      n.heap.keys.card=h.keys.card+zs.length ∧ Extends h n.heap ∧
      ∀ z ∈ zs, ∃ i, (i,z) ∈ pk.events ∧ Linked n.heap loc S T rev i z := by
  obtain ⟨n,c,t,space,size,ext,_,records⟩ := pass_stream gp dis rev h loc xs forward back points ids
  exact ⟨n,c,t,space,size,ext,records⟩

theorem Linked.survives {h k loc S T rev i z} (old : Linked h loc S T rev i z) (keep : Extends h k) :
    Linked k loc S T rev i z := by
  obtain ⟨l,r,adj,mix,span,left,right⟩ := old
  have read {f : Fin 9} {w : Word} (old : FingerTree.Code.read h i f=some w) : FingerTree.Code.read k i f=some w := by
    obtain ⟨row,lk,field⟩ := fetch old
    simp [FingerTree.Code.read,keep _ _ lk,field]
  exact ⟨l,r,adj,mix,span,read left,read right⟩

theorem directions_length (A B : List Point) : (EventLinks.direction A B false).length+(EventLinks.direction A B true).length ≤ A.length+B.length+4 := by
  let zs := (sortedEvents A B).1
  have sum (L : List Tagged) :
      (L.filter (fun z => mirrored z.tag == false)).length+(L.filter (fun z => mirrored z.tag == true)).length=L.length := by
    induction L with
    | nil => rfl
    | cons z zs ih => cases b : mirrored z.tag <;> simp [b,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] at ih ⊢ <;> omega
  have perm := (addSides_spec (finiteEvents A B) (sideEvents A B)).1.length_eq
  have cap : (sideEvents A B).length ≤ 4 := List.length_filterMap_le ..
  have v := meetings_linear A B
  simp only [EventLinks.direction,Bool.false_eq_true,ite_false,ite_true,List.length_reverse]
  rw [sum]
  change (addSides _ _).1.length ≤ _
  rw [perm,List.length_append,finiteEvents,List.length_map]
  omega

private theorem stream_live {h : Storage} {cs : List Incidence.Cell} (stream : Incidence.Stream h cs)
    {i : ℕ} (hit : i ∈ cs.map Prod.fst) : i ∈ h.keys := by
  induction cs with
  | nil => simp at hit
  | cons q cs ih =>
    rcases List.mem_cons.mp hit with rfl | mem
    · obtain ⟨r,lk,_⟩ := fetch stream.1
      exact Finmap.mem_of_lookup_eq_some lk
    · exact ih stream.2.2 mem

/-- Both output tables live simultaneously in the original visible hull's
heap. The two temporary head registers are sufficient to start each sweep. -/
theorem both_streams {S T : Finset Point} (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (h : Storage) (loc : Point → ℕ) (xs : List Cell) (forward : Chain h 5 xs) (back : Chain h 7 xs.reverse)
    (points : xs.map Cell.point=UpperChain (S∪T)) (ids : ∀ q ∈ xs, loc q.point=q.addr) :
    let A := UpperChain S
    let B := UpperChain T
    let pk := EventPacket.pack false h (EventLinks.direction A B false)
    ∃ n k : Memory,
      ∃ c : (machine (ShellIncidence.bytecode false)).Call
        (ShellIncidence.At false 0 (enter pk.heap pk.head (head xs))) (ShellIncidence.At false 5 n),
      let pk' := EventPacket.pack true n.heap (EventLinks.direction A B true)
      ∃ d : (machine (ShellIncidence.bytecode true)).Call
        (ShellIncidence.At true 0 (enter pk'.heap pk'.head (head xs.reverse))) (ShellIncidence.At true 5 k),
        c.time+d.time ≤ 12*(A.length+B.length+2*xs.length)+50 ∧
        max c.space d.space ≤ h.keys.card+A.length+B.length+4 ∧
        k.heap.keys.card ≤ h.keys.card+A.length+B.length+4 ∧ Extends h k.heap ∧
        Incidence.Stream k.heap (EventPacket.slots false pk.events) ∧
        Incidence.Stream k.heap (EventPacket.slots true pk'.events) ∧
        ((pk.events ++ pk'.events).map Prod.fst).Nodup ∧
        ∀ z : Tagged, z.Genuine S T ↔ ∃ i,
          (i,z) ∈ (if mirrored z.tag then pk'.events else pk.events) ∧ Linked k.heap loc S T (mirrored z.tag) i z := by
  let A := UpperChain S
  let B := UpperChain T
  obtain ⟨n,c,t,s,size,ex,stream,w⟩ := pass_stream gp dis false h loc xs forward back points ids
  obtain ⟨k,d,t',s',size',ex',stream',w'⟩ := pass_stream gp dis true n.heap loc xs (ex.chain forward) (ex.chain back) points ids
  have bound := directions_length (UpperChain S) (UpperChain T)
  dsimp only
  refine ⟨n,k,c,d,by omega,max_le (by omega) (by omega),by omega,ex.trans ex',EventPacket.old_stream ex' stream,stream',?_,?_⟩
  · rw [List.map_append,List.nodup_append]
    let old := EventPacket.correct false h (EventLinks.direction A B false)
    let new_ := EventPacket.correct true n.heap (EventLinks.direction A B true)
    refine ⟨old.distinct,new_.distinct,?_⟩
    intro i hi j hj eq
    subst j
    apply new_.privateRows _ hj
    exact stream_live stream (by simpa [EventPacket.slots,List.map_map,Function.comp_def] using hi)
  intro z
  have forward_ := (direction_spec gp dis false).1 z
  have reverse_ := (direction_spec gp dis true).1 z
  cases dir : mirrored z.tag with
  | false =>
    constructor
    · intro g
      obtain ⟨i,m,linked⟩ := w z (forward_.mpr ⟨g,dir⟩)
      exact ⟨i,m,linked.survives ex'⟩
    · rintro ⟨i,m,_⟩
      apply (forward_.mp _).1
      rw [←(EventPacket.correct false h (EventLinks.direction A B false)).items]
      exact List.mem_map_of_mem (f:=Prod.snd) m
  | true =>
    constructor
    · intro g
      exact w' z (reverse_.mpr ⟨g,dir⟩)
    · rintro ⟨i,m,_⟩
      apply (reverse_.mp _).1
      rw [←(EventPacket.correct true n.heap (EventLinks.direction A B true)).items]
      exact List.mem_map_of_mem (f:=Prod.snd) m

theorem both {S T : Finset Point} (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (h : Storage) (loc : Point → ℕ) (xs : List Cell) (forward : Chain h 5 xs) (back : Chain h 7 xs.reverse)
    (points : xs.map Cell.point=UpperChain (S∪T)) (ids : ∀ q ∈ xs, loc q.point=q.addr) :
    let A := UpperChain S
    let B := UpperChain T
    let pk := EventPacket.pack false h (EventLinks.direction A B false)
    ∃ n k : Memory,
      ∃ c : (machine (ShellIncidence.bytecode false)).Call
        (ShellIncidence.At false 0 (enter pk.heap pk.head (head xs))) (ShellIncidence.At false 5 n),
      let pk' := EventPacket.pack true n.heap (EventLinks.direction A B true)
      ∃ d : (machine (ShellIncidence.bytecode true)).Call
        (ShellIncidence.At true 0 (enter pk'.heap pk'.head (head xs.reverse))) (ShellIncidence.At true 5 k),
        c.time+d.time ≤ 12*(A.length+B.length+2*xs.length)+50 ∧
        max c.space d.space ≤ h.keys.card+A.length+B.length+4 ∧
        k.heap.keys.card ≤ h.keys.card+A.length+B.length+4 ∧ Extends h k.heap ∧
        ∀ z : Tagged, z.Genuine S T ↔ ∃ i,
          (i,z) ∈ (if mirrored z.tag then pk'.events else pk.events) ∧ Linked k.heap loc S T (mirrored z.tag) i z := by
  obtain ⟨n,k,c,d,time,space,size,ext,_,_,_,records⟩ := both_streams gp dis h loc xs forward back points ids
  exact ⟨n,k,c,d,time,space,size,ext,records⟩

end DCH.Merger.Physical.NativePartners
