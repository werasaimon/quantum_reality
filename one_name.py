"""One name, interacting parts: how many cuts have the weakest interaction?
O has different values on the states of A. Every cut with O in A is U = diag(V0, V1, ...):
one rotation per eigenspace of O. Two qubits are proved in proofs/Weakest.lean; here is the search.

python3 one_name.py (about a minute)"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
import sys
from multiprocessing import Pool
import numpy as np
from scipy.linalg import expm, block_diag
from scipy.optimize import minimize

PAULI = np.array([[[1, 0], [0, 1]], [[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]], complex)


def random_hermitian(rng, size):
    raw = rng.normal(size=(size, size)) + 1j * rng.normal(size=(size, size))
    return (raw + raw.conj().T) / 2


def hermitian(numbers, size):
    square = numbers.reshape(size, size)
    return np.triu(square) + np.triu(square, 1).T + 1j * (np.tril(square, -1) - np.tril(square, -1).T)


def cut(numbers, size):
    return block_diag(*(expm(1j * hermitian(part, size)) for part in numbers.reshape(-1, size * size)))


def interaction(law, frame, size):
    levels = len(law) // size
    seen = (frame.conj().T @ law @ frame).reshape(levels, size, levels, size)
    of_a, of_b = np.einsum('ikjk->ij', seen) / size, np.einsum('kikj->ij', seen) / levels
    mean = np.trace(of_a) / levels
    return (seen.reshape(len(law), -1) - np.kron(of_a, np.eye(size)) - np.kron(np.eye(levels), of_b)
            + mean * np.eye(len(law)))


def fingerprint(frame, size):
    """Projector on the algebra of B: equal exactly when the cuts are equal, whatever the frames."""
    units = np.eye(size * size).reshape(-1, size, size)
    levels = len(frame) // size
    basis = np.array([(frame @ np.kron(np.eye(levels), unit) @ frame.conj().T).ravel() for unit in units]) / levels ** .5
    return basis.T @ basis.conj()


def search(law, size, order, starts, rng):
    strength = lambda numbers: np.linalg.norm(interaction(law, cut(numbers, size), size), order)
    smooth = lambda numbers: strength(numbers) ** 2
    found = []
    for _ in range(starts):
        start = rng.normal(size=len(law) * size) * 2
        if order == 2:   # largest eigenvalue has kinks: gradient-free, only V1 moves (V0 is redundant)
            pad = lambda x: np.r_[np.zeros(size * size), x]
            run = minimize(lambda x: strength(pad(x)), start[size * size:], method='Nelder-Mead',
                           options=dict(xatol=1e-9, fatol=1e-11, maxiter=4000, maxfev=4000))
            found.append((run.fun, pad(run.x)))
        else:
            run = minimize(smooth, start, options=dict(gtol=1e-7))
            found.append((run.fun ** .5, run.x))
    best = min(value for value, _ in found)
    winners = [fingerprint(cut(x, size), size) for value, x in found if value < best + 1e-5]
    distinct = []
    for one in winners:
        if all(np.linalg.norm(one - other) > 2e-2 for other in distinct): distinct.append(one)
    return best, len(winners), len(distinct), sum(value >= best + 1e-5 for value, _ in found)


def form(law):
    """Two qubits: |local part|^2 is a quadratic form of the unit quaternion joining the eigenspaces.
    Recovered by polarisation from the definition, not from a hand derivation."""
    quaternion = lambda w: w[0] * PAULI[0] + 1j * np.einsum('i,ijk', w[1:], PAULI[1:])
    value = lambda w: (w @ w) * np.linalg.norm(interaction(law, block_diag(np.eye(2), quaternion(w / np.linalg.norm(w))), 2)) ** 2
    unit = np.eye(4)
    table = np.array([[value(a + b) / 2 - value(a) / 2 - value(b) / 2 if i != j else value(a)
                       for j, b in enumerate(unit)] for i, a in enumerate(unit)])
    probe = np.random.default_rng(0).normal(size=(5, 4))
    assert max(abs(value(w) - w @ table @ w) for w in probe) < 1e-9
    return np.linalg.eigvalsh(table)

RANDOM = {  # name: (levels of A, levels of B, order of the norm, starts, laws)
    'A 2, B 2': (2, 2, None, 12, 40), 'A 2, B 2, largest eigenvalue': (2, 2, 2, 12, 12),
    'A 2, B 3': (2, 3, None, 10, 12), 'A 2, B 4': (2, 4, None, 8, 6),
    'A 3, B 2': (3, 2, None, 12, 12), 'A 3, B 3': (3, 3, None, 10, 6), 'A 4, B 2': (4, 2, None, 12, 8)}
SPECIAL = {  # two qubits
    'no interaction': lambda a, b: np.kron(a, PAULI[0]) + np.kron(PAULI[0], b),
    'B decides whether to flip A': lambda a, b: np.kron(PAULI[1], np.diag([0., 1])),
    'O is conserved': lambda a, b: np.kron(PAULI[3], a) + np.kron(PAULI[0], b)}


def job(task):
    kind, seed = task
    rng = np.random.default_rng(seed)
    levels, size, order, starts, _ = RANDOM.get(kind, (2, 2, None, 12, 0))
    law = (SPECIAL[kind](random_hermitian(rng, 2), random_hermitian(rng, 2)) if kind in SPECIAL
           else random_hermitian(rng, levels * size))
    return kind, *search(law, size, order, starts, rng), form(law) if len(law) == 4 and order is None else None


if __name__ == '__main__':
    tasks = [(kind, seed) for kind, row in RANDOM.items() for seed in range(row[-1])]
    tasks += [(kind, seed) for kind in SPECIAL for seed in range(2)]
    with Pool(6) as pool:
        rows = pool.map(job, tasks, chunksize=1)
    for kind in dict.fromkeys(name for name, _ in tasks):
        mine = [row for row in rows if row[0] == kind]
        print(f"{kind}: laws {len(mine)}, different best cuts {sorted({row[3] for row in mine})}, "
              f"starts at the best cut {min(row[2] for row in mine)}+, stuck {sum(row[4] for row in mine)}")
        for row in mine:  # the search must agree with the longest axis of the ellipsoid
            assert row[5] is None or abs(row[1] ** 2 - row[5][0]) < 1e-9
    laws = np.random.default_rng(9)
    gaps = [np.diff(form(random_hermitian(laws, 4))[:2])[0] for _ in range(2000)]
    print(f"2000 random laws, two longest axes never equal: smallest difference {min(gaps):.4f}")
