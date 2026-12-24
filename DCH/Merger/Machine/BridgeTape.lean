module

public import DCH.Merger.Machine.BridgeWindow

/-! A prefix ending at a left facing neighbor, or a suffix starting at a
right facing neighbor, directly on a physical source thread. No arrays
of source indices are constructed by the bridge program. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open PointerMachine FingerTree.Code SourceSplice
open scoped Classical

def atCell (xs : List Cell) (i : ℕ) : Cell := xs[i]?.getD ⟨0,0,(0,0)⟩

theorem atCell_eq {xs : List Cell} {i} (h : i<xs.length) : atCell xs i=xs[i] := by simp [atCell,h]

def rawAt (before xs after : List Cell) (i : ℕ) : Position :=
  ⟨atCell xs i,(before++xs.take i).getLast?,(xs.drop (i+1)++after).head?⟩

def onSide (side : Bool) (extra xs : List Cell) (i : ℕ) : Position :=
  rawAt (if side then extra else []) xs (if side then [] else extra) i

def lastIndex (xs : List Cell) (side : Bool) := if side then 0 else xs.length-1

theorem addr_test {xs : List Cell} (distinct : (xs.map Cell.addr).Nodup) {i j} (hi : i<xs.length) (hj : j<xs.length) :
    Word.ptr (atCell xs i).addr=Word.ptr (atCell xs j).addr ↔ i=j := by
  rw [Word.ptr.injEq,atCell_eq hi,atCell_eq hj]
  refine ⟨fun h => ?_,fun h => by subst j;rfl⟩
  have inj := List.nodup_iff_injective_getElem.mp distinct
  exact Fin.val_eq_of_eq (@inj ⟨i,by simpa using hi⟩ ⟨j,by simpa using hj⟩ (by simpa using h))

theorem last_take {xs : List Cell} {i} (pos : 0 < i) (hi : i<xs.length) : (xs.take i).getLast?=some (atCell xs (i-1)) := by
  have j : i-1<xs.length := by omega
  simp [List.getLast?_take,atCell,j,pos.ne']

theorem head_drop {xs : List Cell} {i} (hi : i+1<xs.length) : (xs.drop (i+1)).head?=some (atCell xs (i+1)) := by
  simp [atCell,hi]

/-- The machine guard is the actual address of the extreme retained
shell. Its equality test deletes exactly the missing inward neighbor. -/
theorem clip_at (side : Bool) (extra xs : List Cell) (distinct : (xs.map Cell.addr).Nodup) {i} (hi : i<xs.length) :
    clipped (onSide side extra xs i) side (.ptr (atCell xs (lastIndex xs side)).addr) = rawAt [] xs [] i := by
  have within : lastIndex xs side < xs.length := by cases side <;> simp [lastIndex] <;> omega
  have hit : Word.ptr (onSide side extra xs i).point.addr=Word.ptr (atCell xs (lastIndex xs side)).addr ↔ i=lastIndex xs side :=
    addr_test distinct hi within
  unfold clipped
  simp only [hit]
  cases side with
  | false =>
    by_cases eq : i=xs.length-1
    · have empty : xs.drop (i+1)=[] := List.drop_eq_nil_of_le (by omega)
      simp only [lastIndex,Bool.false_eq_true,↓reduceIte,eq,onSide,rawAt,List.nil_append,List.append_nil]
      rw [←eq,empty]; rfl
    · have bound : i+1 < xs.length := by omega
      simp [lastIndex,eq,onSide,rawAt,bound]
  | true =>
    by_cases eq : i=0
    · simp [lastIndex,eq,onSide,rawAt]
    · have ne : xs.take i≠[] := by
        intro emp
        have h : min i xs.length=0 := by simpa only [List.length_take,List.length_nil] using congrArg List.length emp
        omega
      simp [lastIndex,eq,onSide,rawAt,List.getLast?_append_of_ne_nil extra ne]

def sourceTape {S : Finset Point} (side : Bool) (extra xs : List Cell) (distinct : (xs.map Cell.addr).Nodup)
    (base : BaseChain S (xs.map Cell.point)) : Tape base.search side where
  raw := onSide side extra xs
  fence := .ptr (atCell xs (lastIndex xs side)).addr
  model i hi := by
    have bound : i<xs.length := by simpa [BaseChain.search] using hi
    rw [clip_at side extra xs distinct bound]
    simp [Position.model,rawAt,BaseChain.search,links,atCell,←List.map_take,←List.map_drop,bound]
  prev i hi pos := by
    have bound : i<xs.length := by simpa [BaseChain.search] using hi
    rw [clip_at side extra xs distinct bound]
    simpa [rawAt,onSide] using last_take pos bound
  next i hi next := by
    have bound : i<xs.length := by simpa [BaseChain.search] using hi
    rw [clip_at side extra xs distinct bound]
    simpa [rawAt,onSide] using head_drop (show i+1<xs.length by simpa [BaseChain.search] using next)

theorem sourceTape_rows {S : Finset Point} (side : Bool) (extra xs : List Cell) (distinct : (xs.map Cell.addr).Nodup)
    (base : BaseChain S (xs.map Cell.point)) {h : Storage} {root}
    (thread : Thread h root (if side then extra++xs else xs++extra)) : (sourceTape side extra xs distinct base).Valid h := by
  intro i hi
  have bound : i<xs.length := by simpa [BaseChain.search] using hi
  let bef := if side then extra else []
  let aft := if side then [] else extra
  have both : bef++xs++aft=(if side then extra++xs else xs++extra) := by cases side <;> simp [bef,aft]
  have eq : xs.take i++atCell xs i::xs.drop (i+1)=xs := by rw [atCell_eq bound,←List.drop_eq_getElem_cons bound,List.take_append_drop]
  have all_ : (bef++xs.take i)++atCell xs i::(xs.drop (i+1)++aft)=bef++xs++aft := by
    rw [←List.cons_append,←List.append_assoc,List.append_assoc bef,eq]
  exact Position.fromThread (all_.symm ▸ both.symm ▸ thread)

end DCH.Merger.Physical.BridgeCode
