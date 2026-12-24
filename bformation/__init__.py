"""B-formation math core (stage 0). Pure standard library."""
from .geometry import positions, bend_point, turn
from .tours import check_rule, build_tour
from .reading import reverse_read
from .address import first_divergence, address_to_point, overlap_check, capacity

__all__ = ["positions", "bend_point", "check_rule", "reverse_read", "first_divergence", "turn",
           "build_tour", "address_to_point", "overlap_check", "capacity"]
